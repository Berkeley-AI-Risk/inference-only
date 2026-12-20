(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-group-retirement-ports ()
  (let* ((p "u_machine.u_machine.u_six_layers.u_datapath.u_projection.")
         (reset (concatenate 'string p "reset_n")))
    `(defsvtv$ fq468-projection-group-retirement :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,reset reset-low :cond rl-c :output reset-low-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "group_q") group :cond group-c :output group-seen)
          (,(concatenate 'string p "groups_q") groups :cond groups-c :output groups-seen)
          (,(concatenate 'string p "rows_q") rows :cond rows-c :output rows-seen)
          (,(concatenate 'string p "expected_row_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p "columns_q") columns :cond columns-c :output columns-seen)
          (,(concatenate 'string p "column_q") column :cond column-c :output column-seen)
          (,(concatenate 'string p "stream_done_seen_q") saved-stream :cond ss-c :output saved-stream-seen)
          (,(concatenate 'string p "engine_done_seen_q") saved-engine :cond se-c :output saved-engine-seen)
          (,(concatenate 'string p "stream_done_transfer") take-stream :cond ts-c :output take-stream-seen)
          (,(concatenate 'string p "engine_done_transfer") take-engine :cond te-c :output take-engine-seen)
          (,(concatenate 'string p "weight_transfer") take-weight :cond tw-c :output take-weight-seen)
          (,(concatenate 'string p "result_valid_o") result-valid :cond rv-c :output result-valid-seen)
          (,(concatenate 'string p "result_ready_i") result-ready :cond rrdy-c :output result-ready-seen)
          (,(concatenate 'string p "group_retiring") retiring :cond retiring-c :output retiring-seen)
          (,(concatenate 'string p "group_retire_protocol_error") retire-error :cond ge-c :output retire-error-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_locked_i") locked :cond locked-c :output locked-seen)
          (,(concatenate 'string p "upstream_fail_closed_i") upstream :cond upstream-c :output upstream-seen)
          (,(concatenate 'string p "fail_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string p "stream_fail") stream-fail :cond sf-c :output stream-fail-seen)
          (,(concatenate 'string p "engine_fail") engine-fail :cond ef-c :output engine-fail-seen)
          (,(concatenate 'string p "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string p "activation_valid_i") activation :cond av-c :output activation-seen)
          (,(concatenate 'string p "activation_protocol_error") activation-error :cond ae-c :output activation-error-seen)
          (,(concatenate 'string p "weight_protocol_error") weight-error :cond we-c :output weight-error-seen)
          (,(concatenate 'string p "result_protocol_error") result-error :cond re-c :output result-error-seen))
         :outputs ((,(concatenate 'string p "group_end_plus_one") group-end)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond rr-c :output reset-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond ra-c :output reset-after-seen))
         :outputs ((,(concatenate 'string p "state_q") next-phase)
                   (,(concatenate 'string p "group_q") next-group)
                   (,(concatenate 'string p "expected_row_q") next-row)
                   (,(concatenate 'string p "column_q") next-column)
                   (,(concatenate 'string p "stream_done_seen_q") next-saved-stream)
                   (,(concatenate 'string p "engine_done_seen_q") next-saved-engine)))))))

(fq468-define-projection-group-retirement-ports)

(defund fq468-projection-group-run-next
    (group groups row column columns saved-stream saved-engine
     take-stream take-engine take-weight result-valid result-ready retiring)
  (let ((complete (equal retiring 1))
        (more (< (+ 1 group) groups))
        (result (and (equal result-valid 1) (equal result-ready 1))))
    (list (if complete (if more 2 4) 3)
          (if (and complete more) (+ 1 group) group)
          (+ row (if result 1 0))
          (cond ((equal take-weight 0) column)
                ((equal (+ 1 column) columns) 0)
                (t (+ 1 column)))
          (if (and (not complete) (or (equal saved-stream 1) (equal take-stream 1))) 1 0)
          (if (and (not complete) (or (equal saved-engine 1) (equal take-engine 1))) 1 0))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-group-retirement-data)
 (make-event
  '(def-svtv-refinement fq468-projection-group-retirement fq468-projection-group-retirement-data
     :svtv-spec fq468-projection-group-retirement-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-group-retirement-guard-algebra
     :svtv fq468-projection-group-retirement :svtv-spec fq468-projection-group-retirement-spec
     :input-vars () :spec-override-vars ()
     :override-vars (group rows row column saved-stream saved-engine take-stream take-engine)
     :unsigned-byte-hyps t :output-vars (group-end retiring-seen retire-error-seen)
     :concl (let ((end (min rows (* 64 (+ 1 group))))
                  (complete (and (or (equal saved-stream 1) (equal take-stream 1))
                                 (or (equal saved-engine 1) (equal take-engine 1)))))
              (and (equal group-end end)
                   (equal retiring-seen (if complete 1 0))
                   (equal retire-error-seen
                          (if (and complete (or (not (equal row end)) (not (equal column 0)))) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-group-retirement-requires-both-done-receipts-and-checks-the-cursors
     :svtv-spec-thmname fq468-projection-group-retirement-guard-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-group-run-successor-algebra
     :svtv fq468-projection-group-retirement :svtv-spec fq468-projection-group-retirement-spec
     :input-vars () :spec-override-vars ()
     :override-vars (group groups row column columns saved-stream saved-engine
                     take-stream take-engine take-weight result-valid result-ready retiring)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (phase 3)
                             (clear 0) (locked 1) (upstream 0) (fail 0) (stream-fail 0) (engine-fail 0)
                             (start 0) (activation 0) (activation-error 0) (weight-error 0)
                             (result-error 0) (retire-error 0))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-group next-row next-column next-saved-stream next-saved-engine)
     :enable (fq468-projection-group-run-next)
     :hyp (and (<= (+ 1 group) groups) (<= groups 64) (< row 8191) (< column columns))
     :concl (equal (list next-phase next-group next-row next-column next-saved-stream next-saved-engine)
                   (fq468-projection-group-run-next
                    group groups row column columns saved-stream saved-engine
                    take-stream take-engine take-weight result-valid result-ready retiring))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-clean-projection-group-run-advances-or-finishes-exactly-on-retirement
     :svtv-spec-thmname fq468-projection-group-run-successor-algebra
     :eliminate-override-vars :all :rule-classes nil)))
