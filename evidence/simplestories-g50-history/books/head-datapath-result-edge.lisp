(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-head-datapath-result ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_datapath.")
         (projection (concatenate 'string path "u_projection.")))
    `(defsvtv$ fq468-head-datapath-result :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "engine_state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string path "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "head_result_index_q") expected :cond expected-c :output expected-seen)
          (,(concatenate 'string path "head_result_descriptor_ok") desc :cond desc-c :output desc-seen)
          (,(concatenate 'string path "private_head_result_ready_i") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string projection "result_valid_o") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string projection "result_row_index_o") row :cond row-c :output row-seen)
          (,(concatenate 'string projection "result_scaled_raw_o") raw :cond raw-c :output raw-seen)
          (,(concatenate 'string projection "result_source_exponent_o") exponent :cond exp-c :output exp-seen)
          (,(concatenate 'string projection "result_last_o") last-row :cond last-c :output last-seen))
         :outputs
         ((,(concatenate 'string projection "result_ready_i") projection-ready)
          (,(concatenate 'string path "norm_input_valid") norm-valid)
          (,(concatenate 'string path "head_result_fire") take-row)
          (,(concatenate 'string path "private_head_result_valid_o") head-valid)
          (,(concatenate 'string path "private_head_result_row_index_o") head-row)
          (,(concatenate 'string path "private_head_result_scaled_raw_o") head-raw)
          (,(concatenate 'string path "private_head_result_source_exponent_o") head-exponent)
          (,(concatenate 'string path "private_head_result_last_o") head-last)))))))

(fq468-define-head-datapath-result)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-head-datapath-result-data)
 (make-event
  '(def-svtv-refinement fq468-head-datapath-result fq468-head-datapath-result-data
     :svtv-spec fq468-head-datapath-result-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-head-datapath-descriptor-algebra
     :svtv fq468-head-datapath-result :svtv-spec fq468-head-datapath-result-spec
     :input-vars () :spec-override-vars () :override-vars (expected row last-row)
     :unsigned-byte-hyps t :output-vars (desc-seen)
     :concl (equal desc-seen
                   (if (and (equal row expected)
                            (equal last-row (if (equal expected 4018) 1 0))) 1 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-head-datapath-checks-exact-row-index-and-tail
     :svtv-spec-thmname fq468-head-datapath-descriptor-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-head-datapath-result-control-algebra
     :svtv fq468-head-datapath-result :svtv-spec fq468-head-datapath-result-spec
     :input-vars () :spec-override-vars () :override-vars (fault clear desc valid ready)
     :override-var-bindings ((phase 8))
     :unsigned-byte-hyps t :output-vars (projection-ready norm-valid take-row head-valid)
     :concl (let* ((qualified (and (equal fault 0) (equal clear 0) (equal desc 1)))
                   (offer (and qualified (equal valid 1))))
              (and (equal projection-ready (if (and qualified (equal ready 1)) 1 0))
                   (equal norm-valid 0)
                   (equal head-valid (if offer 1 0))
                   (equal take-row (if (and offer (equal ready 1)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-head-datapath-gates-projection-retirement
     :svtv-spec-thmname fq468-head-datapath-result-control-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-head-datapath-result-data-algebra
     :svtv fq468-head-datapath-result :svtv-spec fq468-head-datapath-result-spec
     :input-vars () :spec-override-vars () :override-vars (fault clear desc valid row raw exponent last-row)
     :override-var-bindings ((phase 8))
     :unsigned-byte-hyps t :output-vars (head-row head-raw head-exponent head-last)
     :concl (let ((offer (and (equal fault 0) (equal clear 0) (equal desc 1) (equal valid 1))))
              (and (equal head-row (if offer row 0))
                   (equal head-raw (if offer raw 0))
                   (equal head-exponent (if offer exponent 0))
                   (equal head-last (if offer last-row 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-head-datapath-preserves-the-encoded-result
     :svtv-spec-thmname fq468-head-datapath-result-data-algebra
     :eliminate-override-vars :all :rule-classes nil)))
