(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-head-job ()
  (let ((p "u_machine.u_machine.u_six_layers.u_datapath.u_projection."))
    `(defsvtv$ fq468-terminal-head-job :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n") rst-low :cond rl-c :output rl-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string p "fixed_layer_i") offered-layer :cond ol-c :output ol-seen)
          (,(concatenate 'string p "fixed_job_i") offered-job :cond oj-c :output oj-seen)
          (,(concatenate 'string p "activation_exponent_i") offered-exp :cond oe-c :output oe-seen)
          (,(concatenate 'string p "activation_exponent_q") exponent :cond exp-c :output exp-seen)
          (,(concatenate 'string p "layer_q") layer :cond layer-c :output layer-seen)
          (,(concatenate 'string p "job_q") job :cond job-c :output job-seen)
          (,(concatenate 'string p "rows_q") rows :cond rows-c :output rows-seen)
          (,(concatenate 'string p "columns_q") columns :cond cols-c :output cols-seen)
          (,(concatenate 'string p "groups_q") groups :cond groups-c :output groups-seen)
          (,(concatenate 'string p "activation_count_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p "activation_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "activation_i") word :cond word-c :output word-seen)
          (,(concatenate 'string p "activation_last_i") tail :cond tail-c :output tail-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_locked_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string p "upstream_fail_closed_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string p "fail_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string p "stream_fail") stream-fail :cond sf-c :output sf-seen)
          (,(concatenate 'string p "engine_fail") engine-fail :cond ef-c :output ef-seen)
          (,(concatenate 'string p "weight_protocol_error") weight-error :cond we-c :output we-seen)
          (,(concatenate 'string p "result_protocol_error") result-error :cond re-c :output re-seen)
          (,(concatenate 'string p "group_retire_protocol_error") group-error :cond ge-c :output ge-seen)
          (,(concatenate 'string p "stream_done_valid") stream-done :cond sd-c :output sd-seen)
          (,(concatenate 'string p "engine_done_valid") engine-done :cond ed-c :output ed-seen))
         :outputs ((,(concatenate 'string p "start_ready_o") start-ready)
                   (,(concatenate 'string p "start_transfer") start-transfer)
                   (,(concatenate 'string p "activation_ready_o") ready)
                   (,(concatenate 'string p "activation_transfer") transfer)
                   (,(concatenate 'string p "activation_store_write") write)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string p "reset_n") rst-rise :cond rr-c :output rr-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "reset_n") rst-after :cond ra-c :output ra-seen))
         :outputs ((,(concatenate 'string p "state_q") next-phase)
                   (,(concatenate 'string p "fail_q") next-fail)
                   (,(concatenate 'string p "activation_exponent_q") next-exponent)
                   (,(concatenate 'string p "layer_q") next-layer)
                   (,(concatenate 'string p "job_q") next-job)
                   (,(concatenate 'string p "rows_q") next-rows)
                   (,(concatenate 'string p "columns_q") next-columns)
                   (,(concatenate 'string p "groups_q") next-groups)
                   (,(concatenate 'string p "activation_count_q") next-row)))))))

(fq468-define-terminal-head-job)

(defmacro fq468-terminal-head-job-theorem (name algebra vars bindings outputs concl &optional (hyp 't))
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-terminal-head-job :svtv-spec fq468-terminal-head-job-spec
         :input-vars () :spec-override-vars () :override-vars ,vars
         :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1) ,@bindings)
         :unsigned-byte-hyps t :output-vars ,outputs :hyp ,hyp :concl ,concl))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-terminal-head-job-data)
 (make-event
  '(def-svtv-refinement fq468-terminal-head-job fq468-terminal-head-job-data
     :svtv-spec fq468-terminal-head-job-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-terminal-head-job-theorem
  fq468-g50-head-projection-start-latches-its-exponent-and-fixed-shape fq468-head-job-start-algebra
  (offered-exp) ((phase 0) (start 1) (offered-layer 7) (offered-job 7) (valid 0)
                 (locked 1) (clear 0) (upstream 0) (fail 0) (stream-fail 0) (engine-fail 0)
                 (weight-error 0) (result-error 0) (group-error 0) (stream-done 0) (engine-done 0))
  (start-ready start-transfer next-phase next-fail next-exponent next-layer next-job
               next-rows next-columns next-groups next-row)
  (and (equal start-ready 1) (equal start-transfer 1) (equal next-phase 1) (equal next-fail 0)
       (equal next-exponent offered-exp) (equal next-layer 7) (equal next-job 7)
       (equal next-rows 4019) (equal next-columns 256) (equal next-groups 63) (equal next-row 0)))
 (fq468-terminal-head-job-theorem
  fq468-g50-head-projection-load-retires-the-indexed-activation fq468-head-job-load-algebra
  (row valid word tail) ((phase 1) (start 0) (columns 256)
                         (locked 1) (clear 0) (upstream 0) (fail 0) (stream-fail 0) (engine-fail 0)
                         (weight-error 0) (result-error 0) (group-error 0) (stream-done 0) (engine-done 0))
  (ready transfer write next-phase next-fail next-row)
  (let* ((take (equal valid 1))
         (last (equal row 255))
         (bad (and take (or (not (equal tail (if last 1 0))) (equal word 32768)))))
    (and (equal ready 1) (equal transfer valid) (equal write (if (and take (not bad)) 1 0))
         (equal next-phase (cond (bad 7) ((and take last) 2) (t 1)))
         (equal next-fail (if bad 1 0))
         (equal next-row (cond ((or bad (not take)) row) (last 0) (t (+ 1 row))))))
  (< row 256))
 (fq468-terminal-head-job-theorem
  fq468-g50-head-projection-retains-the-latched-descriptor-outside-idle fq468-head-job-retains-algebra
  (phase exponent layer job rows columns groups) ()
  (next-exponent next-layer next-job next-rows next-columns next-groups)
  (and (equal next-exponent exponent) (equal next-layer layer) (equal next-job job)
       (equal next-rows rows) (equal next-columns columns) (equal next-groups groups))
  (not (equal phase 0))))
