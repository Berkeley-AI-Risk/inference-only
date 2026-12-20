(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-head-start-offers ()
  (let* ((shell "u_machine.u_machine.u_token_shell.")
         (dp "u_machine.u_machine.u_six_layers.u_datapath.")
         (job (concatenate 'string dp "u_projection.")))
    `(defsvtv$ fq468-head-start-offers :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string shell "state_q") shell-phase :cond sp-c :output sp-seen)
          (,(concatenate 'string shell "final_norm_exponent_q") final-exp :cond final-c :output final-seen)
          (,(concatenate 'string shell "model_lock_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string shell "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string shell "fail_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string shell "upstream_fault_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string shell "child_fault") child-fault :cond child-c :output child-seen)
          (,(concatenate 'string dp "engine_state_q") dp-phase :cond dp-c :output dp-seen)
          (,(concatenate 'string dp "clear_i") dp-clear :cond dc-c :output dc-seen)
          (,(concatenate 'string dp "fault_q") dp-fail :cond df-c :output df-seen)
          (,(concatenate 'string dp "service_start_seen_q") started :cond started-c :output started-seen)
          (,(concatenate 'string dp "head_activation_exponent_q") saved-exp :cond saved-c :output saved-seen))
         :outputs
         ((,(concatenate 'string shell "private_head_start_valid_o") head-valid)
          (,(concatenate 'string shell "private_head_activation_exponent_o") head-exponent)
          (,(concatenate 'string shell "argmax_start_valid") argmax-valid)
          (,(concatenate 'string job "start_valid_i") job-valid)
          (,(concatenate 'string job "activation_valid_i") activation-valid)
          (,(concatenate 'string dp "head_activation_fire") head-activation-transfer)
          (,(concatenate 'string job "activation_exponent_i") job-exponent)
          (,(concatenate 'string job "fixed_layer_i") job-layer)
          (,(concatenate 'string job "fixed_job_i") job-id)))))))

(fq468-define-head-start-offers)

(defmacro fq468-head-start-offer-theorem (name algebra vars bindings outputs concl)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-head-start-offers :svtv-spec fq468-head-start-offers-spec
         :input-vars () :spec-override-vars () :override-vars ,vars :override-var-bindings ,bindings
         :unsigned-byte-hyps t :output-vars ,outputs :concl ,concl))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-head-start-offers-data)
 (make-event
  '(def-svtv-refinement fq468-head-start-offers fq468-head-start-offers-data
     :svtv-spec fq468-head-start-offers-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-head-start-offer-theorem
  fq468-g50-live-shell-offers-head-start-with-the-final-rms-exponent fq468-head-start-offer-algebra
  (final-exp) ((shell-phase 16) (locked 1) (clear 0) (fail 0) (upstream 0) (child-fault 0))
  (head-valid head-exponent)
  (and (equal head-valid 1) (equal head-exponent final-exp)))
 (fq468-head-start-offer-theorem
  fq468-g50-live-shell-offers-argmax-start fq468-argmax-start-offer-algebra
  () ((shell-phase 17) (locked 1) (clear 0) (fail 0) (upstream 0) (child-fault 0))
  (argmax-valid)
  (equal argmax-valid 1))
 (fq468-head-start-offer-theorem
  fq468-g50-unstarted-head-offers-the-fixed-job-before-any-activation fq468-head-job-offer-algebra
  (saved-exp) ((dp-phase 8) (dp-clear 0) (dp-fail 0) (started 0))
  (job-valid activation-valid head-activation-transfer job-exponent job-layer job-id)
  (and (equal job-valid 1) (equal activation-valid 0) (equal head-activation-transfer 0)
       (equal job-exponent saved-exp) (equal job-layer 7) (equal job-id 7))))
