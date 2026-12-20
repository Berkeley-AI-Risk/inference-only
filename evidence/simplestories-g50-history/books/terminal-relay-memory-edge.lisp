(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-relay-memory (view memory latch write write-row write-word)
  (let ((p "u_machine.u_machine.u_token_shell."))
    `(defsvtv$ ,view :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "stream_index_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p memory) memory :cond memory-c :output memory-seen)
          (,(concatenate 'string p latch) saved :cond saved-c :output saved-seen)
          (,(concatenate 'string p write) write :cond write-c :output write-seen)
          (,(concatenate 'string p write-row) wr :cond wr-c :output wr-seen)
          (,(concatenate 'string p write-word) word :cond word-c :output word-seen)))
        (:label rise :inputs (("core_clk_i" 1)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs ((,(concatenate 'string p latch) next-saved)
                   (,(concatenate 'string p memory) next-memory)))))))

(defmacro fq468-prove-terminal-relay-memory
    (view data spec read-phase send-phase write-phase
     read-edge read-algebra hold-edge hold-algebra write-edge write-algebra retain-edge retain-algebra
     close-edge close-algebra)
  `(progn
     (def-svtv-data-export ,data)
     (make-event '(def-svtv-refinement ,view ,data :svtv-spec ,spec :inclusive-overridekeys t
                   :fsm g50-candidate-board-fsm))
     (make-event
      '(def-svtv-generalized-thm ,read-algebra
         :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (row)
         :override-var-bindings ((phase ,read-phase) (memory (4vec hi lo)))
         :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-saved)
         :hyp (and (unsigned-byte-p 4096 hi) (unsigned-byte-p 4096 lo)
                   (integerp (4vec-part-select (* 16 (- 255 row)) 16 (4vec hi lo))))
         :concl (equal next-saved (4vec-part-select (* 16 (- 255 row)) 16 (4vec hi lo)))))
     (make-event '(def-svtv-to-fsm-thm ,read-edge :svtv-spec-thmname ,read-algebra
                   :eliminate-override-vars :all :rule-classes nil))
     (make-event
      '(def-svtv-generalized-thm ,hold-algebra
         :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (saved)
         :override-var-bindings ((phase ,send-phase))
         :unsigned-byte-hyps t :output-vars (next-saved)
         :concl (equal next-saved saved)))
     (make-event '(def-svtv-to-fsm-thm ,hold-edge :svtv-spec-thmname ,hold-algebra
                   :eliminate-override-vars :all :rule-classes nil))
     (make-event
      '(def-svtv-generalized-thm ,write-algebra
         :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (wr word)
         :override-var-bindings ((write 1))
         :unsigned-byte-hyps t :output-vars (next-memory)
         :output-parts ((4vec-part-select (* 16 (- 255 wr)) 16 next-memory))
         :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
         :concl (equal (4vec-part-select (* 16 (- 255 wr)) 16 next-memory) word)))
     (make-event '(def-svtv-to-fsm-thm ,write-edge :svtv-spec-thmname ,write-algebra
                   :eliminate-override-vars :all :rule-classes nil))
     (make-event
      '(def-svtv-generalized-thm ,retain-algebra
         :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (write wr)
         :override-var-bindings ((memory (4vec hi lo)))
         :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-memory)
         :output-parts ((4vec-part-select (* 16 (- 255 row)) 16 next-memory))
         :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
         :hyp (and (unsigned-byte-p 8 row) (unsigned-byte-p 4096 hi) (unsigned-byte-p 4096 lo)
                   (or (equal write 0) (not (equal row wr)))
                   (integerp (4vec-part-select (* 16 (- 255 row)) 16 (4vec hi lo))))
         :concl (equal (4vec-part-select (* 16 (- 255 row)) 16 next-memory)
                       (4vec-part-select (* 16 (- 255 row)) 16 (4vec hi lo)))))
     (make-event '(def-svtv-to-fsm-thm ,retain-edge :svtv-spec-thmname ,retain-algebra
                   :eliminate-override-vars :all :rule-classes nil))
     (make-event
      '(def-svtv-generalized-thm ,close-algebra
         :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (phase)
         :unsigned-byte-hyps t :output-vars (write-seen)
         :hyp (not (equal phase ,write-phase))
         :concl (equal write-seen 0)))
     (make-event '(def-svtv-to-fsm-thm ,close-edge :svtv-spec-thmname ,close-algebra
                   :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-terminal-relay-memory fq468-head-relay-memory
  "final_norm_mem_q" "final_norm_read_q" "rms_result_transfer" "rms_result_index" "rms_result_mantissa")
 (fq468-prove-terminal-relay-memory
  fq468-head-relay-memory fq468-head-relay-memory-data fq468-head-relay-memory-spec 18 19 14
  fq468-g50-head-relay-reads-the-final-rms-cell fq468-head-relay-read-algebra
  fq468-g50-head-relay-holds-the-word-till-consumed fq468-head-relay-hold-algebra
  fq468-g50-head-relay-stores-the-final-rms-result fq468-head-relay-write-algebra
  fq468-g50-head-relay-preserves-unselected-rms-cells fq468-head-relay-retain-algebra
  fq468-g50-head-relay-closes-writes-outside-final-rms-results fq468-head-relay-close-algebra)
 (fq468-define-terminal-relay-memory fq468-final-rms-relay-memory
  "layer5_mem_q" "layer5_read_q" "layer_result_transfer"
  "private_layer_result_index_i" "private_layer_result_mantissa_i")
 (fq468-prove-terminal-relay-memory
  fq468-final-rms-relay-memory fq468-final-rms-relay-memory-data fq468-final-rms-relay-memory-spec 12 13 8
  fq468-g50-final-rms-relay-reads-the-layer-five-cell fq468-final-rms-relay-read-algebra
  fq468-g50-final-rms-relay-holds-the-word-till-consumed fq468-final-rms-relay-hold-algebra
  fq468-g50-final-rms-relay-stores-the-layer-five-result fq468-final-rms-relay-write-algebra
  fq468-g50-final-rms-relay-preserves-unselected-layer-five-cells fq468-final-rms-relay-retain-algebra
  fq468-g50-final-rms-relay-closes-writes-outside-layer-results fq468-final-rms-relay-close-algebra))
