(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-ddr-request-fifo-destination-ports ()
  (let ((p "u_machine.u_boundary.request_fifo_i."))
    `(defsvtv$ fq468-kv-ddr-request-fifo-destination-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("app_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "m_reset_n_i") reset-low :cond reset-l-c :output reset-low-seen)
          (,(concatenate 'string p "read_binary_q") pointer :cond pointer-c :output pointer-seen)
          (,(concatenate 'string p "read_gray_q") gray :cond gray-c :output gray-seen)
          (,(concatenate 'string p "write_gray_sync2_q") visible :cond visible-c :output visible-seen)
          (,(concatenate 'string p "m_valid_q") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "m_ready_i") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "m_data_q") data :cond data-c :output data-seen)
          (,(concatenate 'string p "memory_q") memory :cond memory-c :output memory-seen))
         :outputs
         ((,(concatenate 'string p "destination_prefetch") prefetch)
          (,(concatenate 'string p "destination_pop") pop)))
        (:label rise :inputs (("app_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "m_reset_n_i") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string p "m_ready_i") ready-rise :cond ready-r-c :output ready-rise-seen)))
        (:label after :inputs (("app_clk_i" 0))
         :overrides ((,(concatenate 'string p "m_reset_n_i") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string p "read_binary_q") next-pointer)
          (,(concatenate 'string p "read_gray_q") next-gray)
          (,(concatenate 'string p "m_valid_q") next-valid)
          (,(concatenate 'string p "m_data_q") next-data)))))))

(fq468-define-kv-ddr-request-fifo-destination-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-request-fifo-destination-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-request-fifo-destination-ports fq468-kv-ddr-request-fifo-destination-data
     :svtv-spec fq468-kv-ddr-request-fifo-destination-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-request-fifo-prefetch-algebra
     :svtv fq468-kv-ddr-request-fifo-destination-ports :svtv-spec fq468-kv-ddr-request-fifo-destination-spec
     :input-vars () :spec-override-vars () :override-vars (pointer gray visible)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (valid 0) (memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil)
     :unsigned-byte-hyps t :output-vars (prefetch pop next-pointer next-gray next-valid next-data)
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (not (equal gray visible))
               (unsigned-byte-p 1272 hi) (unsigned-byte-p 1272 lo)
               (integerp (4vec-part-select (* 318 (- 3 (loghead 2 pointer))) 318 (4vec hi lo))))
     :concl (and (equal prefetch 1) (equal pop 0)
                 (equal next-pointer pointer) (equal next-gray gray) (equal next-valid 1)
                 (equal next-data (4vec-part-select (* 318 (- 3 (loghead 2 pointer))) 318 (4vec hi lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-request-fifo-prefetch-captures-the-visible-owned-slot
     :svtv-spec-thmname fq468-kv-ddr-request-fifo-prefetch-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-request-fifo-pop-algebra
     :svtv fq468-kv-ddr-request-fifo-destination-ports :svtv-spec fq468-kv-ddr-request-fifo-destination-spec
     :input-vars () :spec-override-vars () :override-vars (pointer gray ready data)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (valid 1) (ready-rise ready))
     :unsigned-byte-hyps t :output-vars (prefetch pop next-pointer next-gray next-valid next-data)
     :concl (let ((advanced (loghead 3 (+ 1 pointer))))
              (and (equal prefetch 0) (equal pop ready)
                   (equal next-pointer (if (equal ready 1) advanced pointer))
                   (equal next-gray (if (equal ready 1) (logxor advanced (logtail 1 advanced)) gray))
                   (equal next-valid (if (equal ready 1) 0 1))
                   (equal next-data data)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-request-fifo-holds-its-offer-until-the-app-pops-it
     :svtv-spec-thmname fq468-kv-ddr-request-fifo-pop-algebra
     :eliminate-override-vars :all :rule-classes nil)))
