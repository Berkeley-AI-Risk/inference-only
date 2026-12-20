(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-head-activation ()
  (let* ((p "u_machine.u_machine.u_six_layers.u_datapath.")
         (proj (concatenate 'string p "u_projection.")))
    `(defsvtv$ fq468-terminal-head-activation :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "engine_state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "service_start_seen_q") started :cond start-c :output start-seen)
          (,(concatenate 'string p "input_done_q") done :cond done-c :output done-seen)
          (,(concatenate 'string p "input_index_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p "private_head_activation_valid_i") valid :cond valid-c :output head-valid)
          (,(concatenate 'string p "private_head_activation_index_i") offered-row :cond or-c :output head-row)
          (,(concatenate 'string p "private_head_activation_mantissa_i") word :cond word-c :output head-word)
          (,(concatenate 'string p "private_head_activation_last_i") tail :cond tail-c :output head-last)
          (,(concatenate 'string p "head_activation_exponent_q") exponent :cond exp-c :output exp-seen)
          (,(concatenate 'string proj "activation_ready_o") receiver-ready :cond ready-c :output receiver-ready-seen)
          (,(concatenate 'string proj "activation_count_q") count :cond count-c :output count-seen)
          (,(concatenate 'string proj "columns_q") columns :cond columns-c :output columns-seen))
         :outputs
         ((,(concatenate 'string p "private_head_activation_ready_o") head-ready)
          (,(concatenate 'string p "private_head_activation_exponent_i") head-exponent)
          (,(concatenate 'string p "head_activation_fire") head-transfer)
          (,(concatenate 'string p "head_activation_descriptor_ok") descriptor-ok)
          (,(concatenate 'string proj "activation_valid_i") receiver-valid)
          (,(concatenate 'string proj "activation_i") receiver-word)
          (,(concatenate 'string proj "activation_last_i") receiver-last)
          (,(concatenate 'string proj "activation_exponent_i") receiver-exponent)
          (,(concatenate 'string proj "fixed_layer_i") receiver-layer)
          (,(concatenate 'string proj "fixed_job_i") receiver-job)
          (,(concatenate 'string proj "activation_store_write") receiver-write)))))))

(fq468-define-terminal-head-activation)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-terminal-head-activation-data)
 (make-event
  '(def-svtv-refinement fq468-terminal-head-activation fq468-terminal-head-activation-data
     :svtv-spec fq468-terminal-head-activation-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-head-activation-route-algebra
     :svtv fq468-terminal-head-activation :svtv-spec fq468-terminal-head-activation-spec
     :input-vars () :spec-override-vars ()
     :override-vars (started done row offered-row valid word tail exponent receiver-ready count)
     :override-var-bindings ((phase 8) (fault 0) (clear 0) (columns 256))
     :unsigned-byte-hyps t
     :output-vars (descriptor-ok head-ready head-transfer receiver-valid receiver-word receiver-last
                   receiver-exponent receiver-layer receiver-job receiver-write)
     :hyp (and (< row 256) (equal count row))
     :concl (let* ((live (and (equal started 1) (equal done 0)))
                   (ready (and live (equal receiver-ready 1)))
                   (take (and ready (equal valid 1)))
                   (descriptor (and (equal offered-row row) (not (equal word 32768))
                                    (equal tail (if (equal row 255) 1 0)))))
              (and (equal descriptor-ok (if descriptor 1 0))
                   (equal head-ready (if ready 1 0))
                   (equal head-transfer (if take 1 0))
                   (equal receiver-valid (if (and live (equal valid 1) descriptor) 1 0))
                   (equal receiver-write (if (and take descriptor) 1 0))
                   (equal receiver-word word) (equal receiver-last tail)
                   (equal receiver-exponent exponent) (equal receiver-layer 7) (equal receiver-job 7)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-terminal-head-load-writes-the-same-qualified-activation
     :svtv-spec-thmname fq468-terminal-head-activation-route-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-head-activation-job-algebra
     :svtv fq468-terminal-head-activation :svtv-spec fq468-terminal-head-activation-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((phase 8))
     :unsigned-byte-hyps t :output-vars (receiver-layer receiver-job)
     :concl (and (equal receiver-layer 7) (equal receiver-job 7))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-terminal-head-selects-the-tied-projection-job
     :svtv-spec-thmname fq468-terminal-head-activation-job-algebra
     :eliminate-override-vars :all :rule-classes nil)))
