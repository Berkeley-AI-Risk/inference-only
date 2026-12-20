(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-sink-ports ()
  (let ((path "u_machine.u_machine.u_six_layers.u_datapath."))
    `(defsvtv$ fq468-projection-sink-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "engine_state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string path "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "head_result_index_q") head-row :cond hr-c :output hr-seen)
          (,(concatenate 'string path "private_head_result_ready_i") head-ready :cond hy-c :output hy-seen)
          (,(concatenate 'string path "u_normalizer.input_ready_o") norm-ready :cond ny-c :output ny-seen)
          (,(concatenate 'string path "u_projection.result_valid_o") valid :cond pv-c :output pv-seen)
          (,(concatenate 'string path "u_projection.result_row_index_o") row :cond pi-c :output pi-seen)
          (,(concatenate 'string path "u_projection.result_scaled_raw_o") raw :cond pr-c :output pr-seen)
          (,(concatenate 'string path "u_projection.result_source_exponent_o") exp :cond pe-c :output pe-seen)
          (,(concatenate 'string path "u_projection.result_last_o") last-row :cond pl-c :output pl-seen))
         :outputs
         ((,(concatenate 'string path "u_projection.result_ready_i") projection-ready)
          (,(concatenate 'string path "u_normalizer.input_valid_i") norm-valid)
          (,(concatenate 'string path "u_normalizer.input_row_index_i") norm-row)
          (,(concatenate 'string path "u_normalizer.input_raw_i") norm-raw)
          (,(concatenate 'string path "u_normalizer.input_source_exponent_i") norm-exp)
          (,(concatenate 'string path "u_normalizer.input_last_i") norm-last)
          (,(concatenate 'string path "private_head_result_valid_o") head-valid)
          (,(concatenate 'string path "private_head_result_row_index_o") head-offer-row)
          (,(concatenate 'string path "private_head_result_scaled_raw_o") head-raw)
          (,(concatenate 'string path "private_head_result_source_exponent_o") head-exp)
          (,(concatenate 'string path "private_head_result_last_o") head-last)))))))

(fq468-define-projection-sink-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-sink-data)
 (make-event
  '(def-svtv-refinement fq468-projection-sink-ports fq468-projection-sink-data
     :svtv-spec fq468-projection-sink-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-ordinary-sink-algebra
     :svtv fq468-projection-sink-ports :svtv-spec fq468-projection-sink-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase fault clear norm-ready valid row raw exp last-row)
     :unsigned-byte-hyps t
     :output-vars (projection-ready norm-valid norm-row norm-raw norm-exp norm-last head-valid)
     :hyp (equal phase 2)
     :concl (let ((live (and (equal fault 0) (equal clear 0))))
              (and (equal projection-ready (if live norm-ready 0))
                   (equal norm-valid (if live valid 0))
                   (equal norm-row (if live (loghead 10 row) 0))
                   (equal norm-raw (if live raw 0))
                   (equal norm-exp (if live exp 0))
                   (equal norm-last (if live last-row 0))
                   (equal head-valid 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-ordinary-projection-drives-the-normalizer-input
     :svtv-spec-thmname fq468-projection-ordinary-sink-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-ordinary-sink-control-algebra
     :svtv fq468-projection-sink-ports :svtv-spec fq468-projection-sink-spec
     :input-vars () :spec-override-vars ()
     :override-vars (fault clear norm-ready valid)
     :override-var-bindings ((phase 2))
     :unsigned-byte-hyps t :output-vars (projection-ready norm-valid)
     :concl (let ((live (and (equal fault 0) (equal clear 0))))
              (and (equal projection-ready (if live norm-ready 0))
                   (equal norm-valid (if live valid 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-ordinary-projection-routes-the-handshake-without-a-payload-premise
     :svtv-spec-thmname fq468-projection-ordinary-sink-control-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-ordinary-sink-payload-algebra
     :svtv fq468-projection-sink-ports :svtv-spec fq468-projection-sink-spec
     :input-vars () :spec-override-vars ()
     :override-vars (row raw exp last-row)
     :override-var-bindings ((phase 2) (fault 0) (clear 0))
     :unsigned-byte-hyps t :output-vars (norm-row norm-raw norm-exp norm-last)
     :concl (and (equal norm-row (loghead 10 row))
                 (equal norm-raw raw)
                 (equal norm-exp exp)
                 (equal norm-last last-row))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-live-ordinary-projection-routes-the-row-data-and-tag
     :svtv-spec-thmname fq468-projection-ordinary-sink-payload-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-head-sink-algebra
     :svtv fq468-projection-sink-ports :svtv-spec fq468-projection-sink-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase fault clear head-row head-ready valid row raw exp last-row)
     :unsigned-byte-hyps t
     :output-vars (projection-ready norm-valid head-valid head-offer-row head-raw head-exp head-last)
     :hyp (equal phase 8)
     :concl (let* ((gate (and (equal fault 0) (equal clear 0) (equal row head-row)
                            (equal last-row (if (equal head-row 4018) 1 0))))
                   (offer (and gate (equal valid 1))))
              (and (equal projection-ready (if gate head-ready 0))
                   (equal norm-valid 0)
                   (equal head-valid (if offer 1 0))
                   (equal head-offer-row (if offer row 0))
                   (equal head-raw (if offer raw 0))
                   (equal head-exp (if offer exp 0))
                   (equal head-last (if offer last-row 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-vocabulary-projection-bypasses-the-normalizer
     :svtv-spec-thmname fq468-projection-head-sink-algebra
     :eliminate-override-vars :all :rule-classes nil)))
