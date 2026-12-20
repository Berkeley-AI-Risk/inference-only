(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-ddr-request-fifo-destination-control-ports ()
  (let ((p "u_machine.u_boundary.request_fifo_i."))
    `(defsvtv$ fq468-kv-ddr-request-fifo-destination-control-ports :design *g50-board-design*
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
          (,(concatenate 'string p "m_data_q") data :cond data-c :output data-seen))
         :outputs
         ((,(concatenate 'string p "destination_prefetch") prefetch)
          (,(concatenate 'string p "destination_pop") pop)))
        (:label middle :inputs (("app_clk_i" app-edge))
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

(fq468-define-kv-ddr-request-fifo-destination-control-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-request-fifo-destination-control-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-request-fifo-destination-control-ports
     fq468-kv-ddr-request-fifo-destination-control-data
     :svtv-spec fq468-kv-ddr-request-fifo-destination-control-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-request-fifo-destination-control-algebra
     :svtv fq468-kv-ddr-request-fifo-destination-control-ports
     :svtv-spec fq468-kv-ddr-request-fifo-destination-control-spec
     :input-vars (app-edge) :spec-override-vars () :override-vars (pointer gray visible valid ready)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (ready-rise ready))
     :unsigned-byte-hyps t :output-vars (prefetch pop next-pointer next-gray next-valid)
     :concl
     (let* ((take (and (equal valid 1) (equal ready 1)))
            (fetch (and (equal valid 0) (not (equal gray visible))))
            (advance (and (equal app-edge 1) take))
            (capture (and (equal app-edge 1) fetch))
            (new (loghead 3 (+ 1 pointer))))
       (and (equal prefetch (if fetch 1 0))
            (equal pop (if take 1 0))
            (equal next-pointer (if advance new pointer))
            (equal next-gray (if advance (logxor new (logtail 1 new)) gray))
            (equal next-valid (cond (advance 0) (capture 1) (t valid)))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-request-fifo-destination-advances-only-on-the-app-transfer
     :svtv-spec-thmname fq468-kv-ddr-request-fifo-destination-control-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-request-fifo-destination-no-edge-algebra
     :svtv fq468-kv-ddr-request-fifo-destination-control-ports
     :svtv-spec fq468-kv-ddr-request-fifo-destination-control-spec
     :input-vars (app-edge) :spec-override-vars () :override-vars (data)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1))
     :unsigned-byte-hyps t :output-vars (next-data)
     :hyp (equal app-edge 0)
     :concl (equal next-data data)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-request-fifo-keeps-data-without-an-app-edge
     :svtv-spec-thmname fq468-kv-ddr-request-fifo-destination-no-edge-algebra
     :eliminate-override-vars :all :rule-classes nil)))
