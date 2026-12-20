(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-head-start-shell ()
  (let ((p "u_machine.u_machine.u_token_shell."))
    `(defsvtv$ fq468-head-start-shell :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "rst_n") rst-low :cond rl-c :output rl-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "stream_index_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p "final_norm_exponent_q") exponent :cond exp-c :output exp-seen)
          (,(concatenate 'string p "private_head_start_ready_i") head-ready :cond hr-c :output hr-seen)
          (,(concatenate 'string p "argmax_start_ready") argmax-ready :cond ar-c :output ar-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_lock_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string p "fail_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string p "upstream_fault_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string p "child_fault") child-fault :cond child-c :output child-seen)
          (,(concatenate 'string p "lock_fault") lock-fault :cond lf-c :output lf-seen)
          (,(concatenate 'string p "watchdog_fault") watchdog :cond wd-c :output wd-seen)
          (,(concatenate 'string p "public_protocol_fault") public-fault :cond pub-c :output pub-seen)
          (,(concatenate 'string p "private_protocol_fault") private-fault :cond priv-c :output priv-seen))
         :outputs ((,(concatenate 'string p "private_head_activation_exponent_o") head-exponent)
                   (,(concatenate 'string p "private_head_start_valid_o") head-valid)
                   (,(concatenate 'string p "head_start_transfer") head-transfer)
                   (,(concatenate 'string p "argmax_start_valid") argmax-valid)
                   (,(concatenate 'string p "argmax_start_transfer") argmax-transfer)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string p "rst_n") rst-rise :cond rr-c :output rr-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "rst_n") rst-after :cond ra-c :output ra-seen))
         :outputs ((,(concatenate 'string p "state_q") next-phase)
                   (,(concatenate 'string p "stream_index_q") next-row)
                   (,(concatenate 'string p "final_norm_exponent_q") next-exponent)
                   (,(concatenate 'string p "fail_q") next-fail)))))))

(defmacro fq468-define-head-start-datapath ()
  (let* ((p "u_machine.u_machine.u_six_layers.u_datapath.")
         (pr (concatenate 'string p "u_projection.")))
    `(defsvtv$ fq468-head-start-datapath :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "rst_n") rst-low :cond rl-c :output rl-seen)
          (,(concatenate 'string p "engine_state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "fault_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_lock_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string p "upstream_fault_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string p "child_fault") child-fault :cond child-c :output child-seen)
          (,(concatenate 'string p "stage_done_q") stage-done :cond sd-c :output sd-seen)
          (,(concatenate 'string p "private_stage_valid_i") stage-valid :cond sv-c :output sv-seen)
          (,(concatenate 'string p "ddr_owner_q") owner :cond owner-c :output owner-seen)
          (,(concatenate 'string p "projection_busy") projection-busy :cond pb-c :output pb-seen)
          (,(concatenate 'string p "lookup_busy") lookup-busy :cond lb-c :output lb-seen)
          (,(concatenate 'string p "private_head_start_valid_i") head-valid :cond hv-c :output hv-seen)
          (,(concatenate 'string p "private_head_activation_exponent_i") offered-exp :cond of-c :output of-seen)
          (,(concatenate 'string p "head_activation_exponent_q") saved-exp :cond saved-c :output saved-seen)
          (,(concatenate 'string p "input_index_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p "input_done_q") done :cond done-c :output done-seen)
          (,(concatenate 'string p "service_start_seen_q") started :cond started-c :output started-seen)
          (,(concatenate 'string p "head_done_fire") head-done :cond hd-c :output hd-seen)
          (,(concatenate 'string p "head_activation_fire") take :cond take-c :output take-seen)
          (,(concatenate 'string p "projection_start_ready") ready :cond ready-c :output ready-seen))
         :outputs ((,(concatenate 'string p "private_head_start_ready_o") head-ready)
                   (,(concatenate 'string p "head_start_accept") head-transfer)
                   (,(concatenate 'string pr "start_valid_i") projection-valid)
                   (,(concatenate 'string pr "activation_exponent_i") projection-exponent)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string p "rst_n") rst-rise :cond rr-c :output rr-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "rst_n") rst-after :cond ra-c :output ra-seen))
         :outputs ((,(concatenate 'string p "engine_state_q") next-phase)
                   (,(concatenate 'string p "fault_q") next-fail)
                   (,(concatenate 'string p "head_activation_exponent_q") next-exponent)
                   (,(concatenate 'string p "input_index_q") next-row)
                   (,(concatenate 'string p "input_done_q") next-done)
                   (,(concatenate 'string p "service_start_seen_q") next-started)))))))

(defmacro fq468-head-start-edge-theorem (view spec name algebra vars bindings outputs concl &optional (hyp 't))
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars ,vars
         :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (locked 1) (clear 0)
                                 (fail 0) (upstream 0) (child-fault 0) ,@bindings)
         :unsigned-byte-hyps t :output-vars ,outputs :hyp ,hyp :concl ,concl))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-head-start-shell)
 (def-svtv-data-export fq468-head-start-shell-data)
 (make-event
  '(def-svtv-refinement fq468-head-start-shell fq468-head-start-shell-data
     :svtv-spec fq468-head-start-shell-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-head-start-edge-theorem
  fq468-head-start-shell fq468-head-start-shell-spec
  fq468-g50-shell-head-start-offers-the-retained-final-rms-exponent fq468-shell-head-start-algebra
  (head-ready exponent) ((phase 16) (lock-fault 0) (watchdog 0) (public-fault 0) (private-fault 0))
  (head-exponent head-valid head-transfer next-phase next-exponent next-fail)
  (and (equal head-exponent exponent) (equal head-valid 1) (equal head-transfer head-ready)
       (equal next-phase (if (equal head-ready 1) 17 16))
       (equal next-exponent exponent) (equal next-fail 0)))
 (fq468-head-start-edge-theorem
  fq468-head-start-shell fq468-head-start-shell-spec
  fq468-g50-shell-argmax-start-opens-the-head-frame-at-row-zero fq468-shell-argmax-start-algebra
  (argmax-ready row exponent) ((phase 17) (lock-fault 0) (watchdog 0) (public-fault 0) (private-fault 0))
  (argmax-valid argmax-transfer next-phase next-row next-exponent next-fail)
  (and (equal argmax-valid 1) (equal argmax-transfer argmax-ready)
       (equal next-phase (if (equal argmax-ready 1) 18 17))
       (equal next-row (if (equal argmax-ready 1) 0 row))
       (equal next-exponent exponent) (equal next-fail 0)))
 (fq468-define-head-start-datapath)
 (def-svtv-data-export fq468-head-start-datapath-data)
 (make-event
  '(def-svtv-refinement fq468-head-start-datapath fq468-head-start-datapath-data
     :svtv-spec fq468-head-start-datapath-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-head-start-edge-theorem
  fq468-head-start-datapath fq468-head-start-datapath-spec
  fq468-g50-datapath-accepts-the-head-start-and-captures-its-exponent fq468-datapath-head-start-algebra
  (offered-exp) ((phase 0) (head-valid 1) (stage-valid 0) (stage-done 0) (owner 0)
                 (projection-busy 0) (lookup-busy 0))
  (head-ready head-transfer next-phase next-exponent next-row next-done next-started next-fail)
  (and (equal head-ready 1) (equal head-transfer 1) (equal next-phase 8)
       (equal next-exponent offered-exp) (equal next-row 0) (equal next-done 0)
       (equal next-started 0) (equal next-fail 0)))
 (fq468-head-start-edge-theorem
  fq468-head-start-datapath fq468-head-start-datapath-spec
  fq468-g50-datapath-head-load-retains-the-exponent-and-advances-on-transfer fq468-datapath-head-load-algebra
  (saved-exp started done row take ready) ((phase 8) (head-done 0))
  (projection-valid projection-exponent next-phase next-exponent next-row next-done next-started next-fail)
  (and (equal projection-valid (if (equal started 0) 1 0))
       (equal projection-exponent saved-exp)
       (equal next-phase 8) (equal next-exponent saved-exp) (equal next-fail 0)
       (equal next-started (if (or (equal started 1) (equal ready 1)) 1 0))
       (equal next-row (if (and (equal take 1) (< row 255)) (+ 1 row) row))
       (equal next-done (if (and (equal take 1) (equal row 255)) 1 done)))
  (< row 256)))
