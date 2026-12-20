(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-head-group-activation-clock ()
  (let ((p "u_machine.u_machine.u_six_layers.u_datapath.u_projection."))
    `(defsvtv$ fq468-head-group-activation-clock :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-low :cond low-c :output low-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "model_locked_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "upstream_fail_closed_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string p "fail_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string p "stream_fail") stream-fail :cond sf-c :output sf-seen)
          (,(concatenate 'string p "engine_fail") engine-fail :cond ef-c :output ef-seen)
          (,(concatenate 'string p "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string p "activation_valid_i") act-valid :cond act-c :output act-valid-seen)
          (,(concatenate 'string p "weight_transfer") take :cond take-c :output take-seen)
          (,(concatenate 'string p "weight_protocol_error") weight-error :cond we-c :output we-seen)
          (,(concatenate 'string p "result_protocol_error") result-error :cond re-c :output re-seen)
          (,(concatenate 'string p "group_retire_protocol_error") retire-error :cond ge-c :output ge-seen)
          (,(concatenate 'string p "stream_done_valid") stream-done :cond sd-c :output sd-seen)
          (,(concatenate 'string p "engine_done_valid") engine-done :cond ed-c :output ed-seen)
          (,(concatenate 'string p "stream_start_transfer") group-start :cond ss-c :output ss-seen)
          (,(concatenate 'string p "columns_q") columns :cond cols-c :output cols-seen)
          (,(concatenate 'string p "groups_q") groups :cond groups-c :output groups-seen)
          (,(concatenate 'string p "column_q") column :cond col-c :output col-seen)
          (,(concatenate 'string p "group_q") group :cond group-c :output group-seen))
         :outputs
         ((,(concatenate 'string p "activation_store_write") write)
          (,(concatenate 'string p "activation_store_read") read)
          (,(concatenate 'string p "activation_store_read_address") read-address)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string p "reset_n") reset-rise :cond rise-c :output rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "reset_n") reset-after :cond after-c :output after-seen))
         :outputs
         ((,(concatenate 'string p "state_q") next-phase)
          (,(concatenate 'string p "column_q") next-column)))))))

(fq468-define-head-group-activation-clock)

(defmacro fq468-prove-head-group-activation-clock (name algebra vars bindings outputs claim &optional (hyp 't))
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-head-group-activation-clock :svtv-spec fq468-head-group-activation-clock-spec
         :input-vars () :spec-override-vars () :override-vars ,vars
         :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                                 (locked 1) (clear 0) (upstream 0) (fail 0)
                                 (stream-fail 0) (engine-fail 0) (start 0) (act-valid 0)
                                 (weight-error 0) (result-error 0) (retire-error 0) ,@bindings)
         :unsigned-byte-hyps t :output-vars ,outputs :hyp ,hyp :concl ,claim))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-head-group-activation-clock-data)
 (make-event
  '(def-svtv-refinement fq468-head-group-activation-clock fq468-head-group-activation-clock-data
     :svtv-spec fq468-head-group-activation-clock-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-prove-head-group-activation-clock
  fq468-g50-head-group-start-keeps-the-primed-activation-column fq468-head-group-start-activation-algebra
  (group-start) ((phase 2) (take 0) (column 0) (stream-done 0) (engine-done 0))
  (write read next-column next-phase)
  (and (equal write 0) (equal read 0) (equal next-column 0)
       (equal next-phase (if (equal group-start 1) 3 2))))
 (fq468-prove-head-group-activation-clock
  fq468-g50-head-group-weight-transfer-prefetches-the-next-physical-column fq468-head-group-run-activation-algebra
  (take column group) ((phase 3) (columns 256) (groups 63))
  (write read read-address next-column)
  (let* ((advance (equal take 1))
         (last-column (equal column 255))
         (prefetch (and advance (or (not last-column) (< group 62))))
         (next (if advance (if last-column 0 (+ 1 column)) column)))
    (and (equal write 0)
         (equal read (if prefetch 1 0))
         (implies prefetch (equal read-address next))
         (equal next-column next)))
  (and (< column 256) (< group 63))))
