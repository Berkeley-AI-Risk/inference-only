(in-package "SV")

(include-book "kv-ddr-response-fifo-source-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-ddr-response-pop (valid ready)
  (and (equal valid 1) (equal ready 1)))

(defund fq468-kv-ddr-response-read-pointer (pointer valid ready)
  (if (fq468-kv-ddr-response-pop valid ready)
      (loghead 3 (+ 1 pointer))
    pointer))

(defund fq468-kv-ddr-response-prefetch (pointer gray visible valid ready)
  (or (and (equal valid 0) (not (equal gray visible)))
      (and (fq468-kv-ddr-response-pop valid ready)
           (not (equal (fq468-kv-ddr-fifo-gray (loghead 3 (+ 1 pointer))) visible)))))

(defund fq468-kv-ddr-response-captures (core-edge pointer gray visible valid ready)
  (and (equal core-edge 1)
       (fq468-kv-ddr-response-prefetch pointer gray visible valid ready)))

(defmacro fq468-define-kv-ddr-response-fifo-destination-ports ()
  (let ((p "u_machine.u_boundary.response_fifo_i."))
    `(defsvtv$ fq468-kv-ddr-response-fifo-destination-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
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
        (:label middle :inputs (("core_clk_i" core-edge))
         :overrides
         ((,(concatenate 'string p "m_reset_n_i") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string p "m_ready_i") ready-rise :cond ready-r-c :output ready-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "m_reset_n_i") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string p "read_binary_q") next-pointer)
          (,(concatenate 'string p "read_gray_q") next-gray)
          (,(concatenate 'string p "m_valid_q") next-valid)
          (,(concatenate 'string p "m_data_q") next-data)))))))

(fq468-define-kv-ddr-response-fifo-destination-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-response-fifo-destination-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-response-fifo-destination-ports
     fq468-kv-ddr-response-fifo-destination-data
     :svtv-spec fq468-kv-ddr-response-fifo-destination-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-response-fifo-destination-control-algebra
     :svtv fq468-kv-ddr-response-fifo-destination-ports
     :svtv-spec fq468-kv-ddr-response-fifo-destination-spec
     :input-vars (core-edge) :spec-override-vars () :override-vars (pointer gray visible valid ready)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (ready-rise ready))
     :unsigned-byte-hyps t :output-vars (prefetch pop next-pointer next-gray next-valid)
     :enable (fq468-kv-ddr-response-pop fq468-kv-ddr-response-read-pointer
              fq468-kv-ddr-response-prefetch fq468-kv-ddr-fifo-gray)
     :concl
     (let* ((take (fq468-kv-ddr-response-pop valid ready))
            (fetch (fq468-kv-ddr-response-prefetch pointer gray visible valid ready))
            (selected (fq468-kv-ddr-response-read-pointer pointer valid ready))
            (advance (and (equal core-edge 1) take)))
       (and (equal prefetch (if fetch 1 0))
            (equal pop (if take 1 0))
            (equal next-pointer (if advance selected pointer))
            (equal next-gray (if advance (fq468-kv-ddr-fifo-gray selected) gray))
            (equal next-valid (if (equal core-edge 1)
                                  (cond (fetch 1) (take 0) (t valid))
                                valid))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-response-fifo-control-follows-the-core-edge-and-lookahead
     :svtv-spec-thmname fq468-kv-ddr-response-fifo-destination-control-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-response-fifo-destination-data-algebra
     :svtv fq468-kv-ddr-response-fifo-destination-ports
     :svtv-spec fq468-kv-ddr-response-fifo-destination-spec
     :input-vars (core-edge) :spec-override-vars () :override-vars (pointer gray visible valid ready data)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (ready-rise ready) (memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil)
     :unsigned-byte-hyps t :output-vars (next-data)
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=
              fq468-kv-ddr-response-slot fq468-kv-ddr-response-pop fq468-kv-ddr-response-captures
              fq468-kv-ddr-response-read-pointer fq468-kv-ddr-response-prefetch fq468-kv-ddr-fifo-gray)
     :hyp (and (unsigned-byte-p 1040 hi) (unsigned-byte-p 1040 lo)
               (or (not (fq468-kv-ddr-response-captures core-edge pointer gray visible valid ready))
                   (integerp (fq468-kv-ddr-response-slot
                              (fq468-kv-ddr-response-read-pointer pointer valid ready) (4vec hi lo)))))
     :concl
     (equal next-data (if (fq468-kv-ddr-response-captures core-edge pointer gray visible valid ready)
                          (fq468-kv-ddr-response-slot
                           (fq468-kv-ddr-response-read-pointer pointer valid ready) (4vec hi lo))
                        data))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-response-fifo-captures-the-selected-current-or-next-slot
     :svtv-spec-thmname fq468-kv-ddr-response-fifo-destination-data-algebra
     :eliminate-override-vars :all :rule-classes nil)))
