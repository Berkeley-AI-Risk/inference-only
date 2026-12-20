(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-column-cursor-ports ()
  (let* ((parent "u_machine.u_machine.u_six_layers.u_datapath.u_projection.")
         (adapter (concatenate 'string parent "u_shared_engine."))
         (engine (concatenate 'string adapter "u_engine."))
         (rst (concatenate 'string parent "reset_n")))
    `(defsvtv$ fq468-projection-column-cursor-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,rst rst-low :cond rst-low-c :output rst-low-seen)
          (,(concatenate 'string parent "state_q") parent-phase :cond pp-c :output pp-seen)
          (,(concatenate 'string parent "column_q") parent-column :cond pc-c :output pc-seen)
          (,(concatenate 'string parent "columns_q") parent-columns :cond pcs-c :output pcs-seen)
          (,(concatenate 'string parent "weight_transfer") take :cond take-c :output take-seen)
          (,(concatenate 'string parent "stream_start_transfer") group-start :cond gs-c :output gs-seen)
          (,(concatenate 'string parent "start_valid_i") outer-start :cond os-c :output os-seen)
          (,(concatenate 'string parent "activation_valid_i") load :cond load-c :output load-seen)
          (,(concatenate 'string parent "activation_protocol_error") activation-error :cond ae-c :output ae-seen)
          (,(concatenate 'string parent "weight_protocol_error") weight-error :cond we-c :output we-seen)
          (,(concatenate 'string parent "result_protocol_error") result-error :cond re-c :output re-seen)
          (,(concatenate 'string parent "group_retire_protocol_error") retire-error :cond ge-c :output ge-seen)
          (,(concatenate 'string parent "group_retiring") retiring :cond retiring-c :output retiring-seen)
          (,(concatenate 'string parent "stream_done_valid") stream-done :cond sd-c :output sd-seen)
          (,(concatenate 'string parent "engine_done_valid") engine-done :cond ed-c :output ed-seen)
          (,(concatenate 'string parent "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string parent "model_locked_i") locked :cond locked-c :output locked-seen)
          (,(concatenate 'string parent "upstream_fail_closed_i") upstream :cond upstream-c :output upstream-seen)
          (,(concatenate 'string parent "fail_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string parent "stream_fail") stream-fail :cond sf-c :output sf-seen)
          (,(concatenate 'string parent "engine_fail") engine-fail :cond ef-c :output ef-seen)
          (,(concatenate 'string parent "stream_weight_valid") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string parent "stream_weight_last") last :cond last-c :output last-seen)
          (,(concatenate 'string parent "stream_group_valid") header-valid :cond hv-c :output hv-seen)
          (,(concatenate 'string adapter "state_q") adapter-phase :cond ap-c :output ap-seen)
          (,(concatenate 'string adapter "engine_weight_ready") engine-ready :cond er-c :output er-seen)
          (,(concatenate 'string adapter "engine_fail") child-fail :cond cf-c :output cf-seen)
          (,(concatenate 'string adapter "fail_q") adapter-fail :cond af-c :output af-seen))
         :outputs ((,(concatenate 'string engine "weight_fire") engine-take)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,rst rst-rise :cond rst-rise-c :output rst-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,rst rst-after :cond rst-after-c :output rst-after-seen))
         :outputs
         ((,(concatenate 'string parent "column_q") next-parent-column)
          (,(concatenate 'string parent "columns_q") next-parent-columns)
          (,(concatenate 'string parent "state_q") next-parent-phase)
          (,(concatenate 'string adapter "state_q") next-adapter-phase)))))))

(fq468-define-projection-column-cursor-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-column-cursor-data)
 (make-event
  '(def-svtv-refinement fq468-projection-column-cursor-ports fq468-projection-column-cursor-data
     :svtv-spec fq468-projection-column-cursor-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-column-adapter-admission-algebra
     :svtv fq468-projection-column-cursor-ports :svtv-spec fq468-projection-column-cursor-spec
     :input-vars () :spec-override-vars () :override-vars (valid engine-ready)
     :override-var-bindings ((adapter-phase 2) (locked 1) (clear 0) (upstream 0) (fail 0) (adapter-fail 0))
     :unsigned-byte-hyps t :output-vars (take-seen engine-take)
     :concl (and (equal take-seen (if (and (equal valid 1) (equal engine-ready 1)) 1 0))
                 (equal engine-take take-seen))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-clean-adapter-shares-the-parent-and-engine-weight-transfer
     :svtv-spec-thmname fq468-projection-column-adapter-admission-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-adapter-terminal-algebra
     :svtv fq468-projection-column-cursor-ports :svtv-spec fq468-projection-column-cursor-spec
     :input-vars () :spec-override-vars () :override-vars (valid last engine-ready)
     :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (adapter-phase 2)
                             (locked 1) (clear 0) (upstream 0) (fail 0) (adapter-fail 0)
                             (child-fail 0) (header-valid 0))
     :unsigned-byte-hyps t :output-vars (next-adapter-phase)
     :concl (equal next-adapter-phase
                   (if (and (equal valid 1) (equal engine-ready 1) (equal last 1)) 3 2))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-adapter-enters-wait-only-on-terminal-weight-transfer
     :svtv-spec-thmname fq468-projection-adapter-terminal-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-parent-cursor-algebra
     :svtv fq468-projection-column-cursor-ports :svtv-spec fq468-projection-column-cursor-spec
     :input-vars () :spec-override-vars () :override-vars (parent-column parent-columns take)
     :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (parent-phase 3)
                             (clear 0) (locked 1) (upstream 0) (fail 0) (stream-fail 0) (engine-fail 0)
                             (outer-start 0) (load 0) (activation-error 0) (weight-error 0)
                             (result-error 0) (retire-error 0) (retiring 0))
     :unsigned-byte-hyps t :output-vars (next-parent-column next-parent-columns next-parent-phase)
     :hyp (< parent-column parent-columns)
     :concl (and (equal next-parent-phase 3) (equal next-parent-columns parent-columns)
                 (equal next-parent-column
                        (cond ((equal take 0) parent-column)
                              ((equal (+ 1 parent-column) parent-columns) 0)
                              (t (+ 1 parent-column)))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-parent-column-advances-only-on-transfer-and-wraps
     :svtv-spec-thmname fq468-projection-parent-cursor-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-parent-group-open-algebra
     :svtv fq468-projection-column-cursor-ports :svtv-spec fq468-projection-column-cursor-spec
     :input-vars () :spec-override-vars () :override-vars (parent-columns)
     :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (parent-phase 2) (group-start 1)
                             (clear 0) (locked 1) (upstream 0) (fail 0) (stream-fail 0) (engine-fail 0)
                             (outer-start 0) (load 0) (activation-error 0) (weight-error 0)
                             (result-error 0) (retire-error 0) (stream-done 0) (engine-done 0))
     :unsigned-byte-hyps t :output-vars (next-parent-column next-parent-columns next-parent-phase)
     :concl (and (equal next-parent-column 0) (equal next-parent-columns parent-columns)
                 (equal next-parent-phase 3))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-parent-opens-the-stream-at-column-zero
     :svtv-spec-thmname fq468-projection-parent-group-open-algebra
     :eliminate-override-vars :all :rule-classes nil)))
