(in-package "SV")

(include-book "terminal-final-rms-input-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-final-rms-vector-ram ()
  (let ((p "u_machine.u_machine.u_token_shell.u_final_rmsnorm."))
    `(defsvtv$ fq468-final-rms-vector-ram :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "vector_mem_q") memory :cond memory-c :output memory-seen)
          (,(concatenate 'string p "vector_write_enable") write :cond write-c :output write-seen)
          (,(concatenate 'string p "input_row_index_i") row :cond row-c :output row-seen)
          (,(concatenate 'string p "input_mantissa_i") word :cond word-c :output word-seen)
          (,(concatenate 'string p "vector_read_enable") read :cond read-c :output read-seen)
          (,(concatenate 'string p "lane_index_q") lane :cond lane-c :output lane-seen)))
        (:label rise :inputs (("core_clk_i" 1)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs ((,(concatenate 'string p "vector_mem_q") next-memory)
                   (,(concatenate 'string p "vector_read_q") next-read)))))))

(fq468-define-final-rms-vector-ram)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-final-rms-vector-ram-data)
 (make-event
  '(def-svtv-refinement fq468-final-rms-vector-ram fq468-final-rms-vector-ram-data
     :svtv-spec fq468-final-rms-vector-ram-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-vector-write-algebra
     :svtv fq468-final-rms-vector-ram :svtv-spec fq468-final-rms-vector-ram-spec
     :input-vars () :spec-override-vars () :override-vars (row word)
     :override-var-bindings ((write 1))
     :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select (* 16 (- 255 row)) 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :concl (equal (4vec-part-select (* 16 (- 255 row)) 16 next-memory) word)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-vector-captures-the-physical-input-word
     :svtv-spec-thmname fq468-final-rms-vector-write-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-vector-retain-algebra
     :svtv fq468-final-rms-vector-ram :svtv-spec fq468-final-rms-vector-ram-spec
     :input-vars () :spec-override-vars () :override-vars (write row)
     :override-var-bindings ((memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select (* 16 (- 255 watched)) 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (unsigned-byte-p 8 watched) (unsigned-byte-p 4096 hi) (unsigned-byte-p 4096 lo)
               (or (equal write 0) (not (equal row watched)))
               (integerp (4vec-part-select (* 16 (- 255 watched)) 16 (4vec hi lo))))
     :concl (equal (4vec-part-select (* 16 (- 255 watched)) 16 next-memory)
                   (4vec-part-select (* 16 (- 255 watched)) 16 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-vector-keeps-a-known-unselected-word
     :svtv-spec-thmname fq468-final-rms-vector-retain-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-vector-read-algebra
     :svtv fq468-final-rms-vector-ram :svtv-spec fq468-final-rms-vector-ram-spec
     :input-vars () :spec-override-vars () :override-vars (lane)
     :override-var-bindings ((read 1) (memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-read)
     :hyp (and (unsigned-byte-p 4096 hi) (unsigned-byte-p 4096 lo)
               (integerp (4vec-part-select (* 16 (- 255 lane)) 16 (4vec hi lo))))
     :concl (equal next-read (4vec-part-select (* 16 (- 255 lane)) 16 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-vector-read-returns-the-pre-edge-lane
     :svtv-spec-thmname fq468-final-rms-vector-read-algebra :eliminate-override-vars :all :rule-classes nil)))
