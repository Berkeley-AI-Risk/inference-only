(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-result-wrapper-ports ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_datapath.u_projection.")
         (reset (concatenate 'string path "reset_n")))
    `(defsvtv$ fq468-projection-result-wrapper-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,reset rst-low :cond rst-low-c :output rst-low-seen)
          (,(concatenate 'string path "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string path "expected_row_q") expected :cond expected-c :output expected-seen)
          (,(concatenate 'string path "rows_q") rows :cond rows-c :output rows-seen)
          (,(concatenate 'string path "group_last_row") group-last :cond gl-c :output gl-seen)
          (,(concatenate 'string path "engine_result_valid") engine-valid :cond ev-c :output ev-seen)
          (,(concatenate 'string path "engine_result_row") engine-row :cond er-c :output er-seen)
          (,(concatenate 'string path "engine_result_scaled") engine-raw :cond ew-c :output ew-seen)
          (,(concatenate 'string path "engine_result_exponent") engine-exp :cond ee-c :output ee-seen)
          (,(concatenate 'string path "engine_result_group_last") engine-last :cond el-c :output el-seen)
          (,(concatenate 'string path "result_ready_i") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string path "result_valid_o") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string path "result_protocol_error") result-error :cond re-c :output re-seen)
          (,(concatenate 'string path "integrated_fail") integrated-fail :cond if-c :output if-seen)
          (,(concatenate 'string path "upstream_fail_closed_i") upstream-fail :cond uf-c :output uf-seen)
          (,(concatenate 'string path "fail_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string path "stream_fail") stream-fail :cond sf-c :output sf-seen)
          (,(concatenate 'string path "engine_fail") engine-fail :cond ef-c :output ef-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "model_locked_i") locked :cond locked-c :output locked-seen)
          (,(concatenate 'string path "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string path "activation_valid_i") activation :cond act-c :output act-seen)
          (,(concatenate 'string path "activation_protocol_error") activation-error :cond ae-c :output ae-seen)
          (,(concatenate 'string path "weight_protocol_error") weight-error :cond we-c :output we-seen)
          (,(concatenate 'string path "group_retire_protocol_error") retire-error :cond ge-c :output ge-seen))
         :outputs
         ((,(concatenate 'string path "engine_result_ready") engine-ready)
          (,(concatenate 'string path "result_row_index_o") offered-row)
          (,(concatenate 'string path "result_scaled_raw_o") offered-raw)
          (,(concatenate 'string path "result_source_exponent_o") offered-exp)
          (,(concatenate 'string path "result_last_o") offered-job-last)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset rst-rise :cond rst-rise-c :output rst-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset rst-after :cond rst-after-c :output rst-after-seen))
         :outputs ((,(concatenate 'string path "expected_row_q") next-expected)))))))

(fq468-define-projection-result-wrapper-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-result-wrapper-data)
 (make-event
  '(def-svtv-refinement fq468-projection-result-wrapper-ports fq468-projection-result-wrapper-data
     :svtv-spec fq468-projection-result-wrapper-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-result-wrapper-gate-algebra
     :svtv fq468-projection-result-wrapper-ports :svtv-spec fq468-projection-result-wrapper-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase engine-valid result-error ready integrated-fail clear)
     :unsigned-byte-hyps t :output-vars (valid-seen engine-ready)
     :concl (let ((gate (and (equal phase 3) (equal result-error 0)
                             (equal integrated-fail 0) (equal clear 0))))
              (and (equal valid-seen (if (and gate (equal engine-valid 1)) 1 0))
                   (equal engine-ready (if (and gate (equal ready 1)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-wrapper-shares-one-result-gate
     :svtv-spec-thmname fq468-projection-result-wrapper-gate-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-result-wrapper-comparator-algebra
     :svtv fq468-projection-result-wrapper-ports :svtv-spec fq468-projection-result-wrapper-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase expected rows group-last engine-row engine-last)
     :override-var-bindings ((engine-valid 1))
     :unsigned-byte-hyps t :output-vars (re-seen)
     :concl (equal re-seen
                   (if (and (equal phase 3) (equal engine-row expected) (< engine-row rows)
                            (equal engine-last (if (equal engine-row group-last) 1 0))) 0 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-wrapper-rejects-a-mismatched-valid-tag
     :svtv-spec-thmname fq468-projection-result-wrapper-comparator-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-result-wrapper-data-algebra
     :svtv fq468-projection-result-wrapper-ports :svtv-spec fq468-projection-result-wrapper-spec
     :input-vars () :spec-override-vars ()
     :override-vars (rows engine-row engine-raw engine-exp)
     :override-var-bindings ((phase 3) (engine-valid 1) (result-error 0) (integrated-fail 0) (clear 0))
     :unsigned-byte-hyps t :output-vars (offered-row offered-raw offered-exp offered-job-last)
     :hyp (< 0 rows)
     :concl (and (equal offered-row engine-row)
                 (equal offered-raw engine-raw)
                 (equal offered-exp engine-exp)
                 (equal offered-job-last (if (equal (+ 1 engine-row) rows) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-wrapper-publishes-the-valid-engine-payload
     :svtv-spec-thmname fq468-projection-result-wrapper-data-algebra
     :eliminate-override-vars :all :rule-classes nil))

 ;; An empty slot may retain an uninitialized tag. Only the handshake
 ;; controls and the payload outputs masked by VALID are relevant here.
 (make-event
  '(def-svtv-generalized-thm fq468-projection-result-wrapper-empty-algebra
     :svtv fq468-projection-result-wrapper-ports :svtv-spec fq468-projection-result-wrapper-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase ready integrated-fail clear)
     :override-var-bindings ((engine-valid 0))
     :unsigned-byte-hyps t :output-vars (re-seen valid-seen engine-ready offered-raw offered-exp)
     :concl (and (equal re-seen 0)
                 (equal valid-seen 0)
                 (equal offered-raw 0)
                 (equal offered-exp 0)
                 (equal engine-ready
                        (if (and (equal phase 3) (equal integrated-fail 0)
                                 (equal clear 0) (equal ready 1))
                            1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-wrapper-masks-an-empty-engine-offer
     :svtv-spec-thmname fq468-projection-result-wrapper-empty-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-result-wrapper-counter-algebra
     :svtv fq468-projection-result-wrapper-ports :svtv-spec fq468-projection-result-wrapper-spec
     :input-vars () :spec-override-vars () :override-vars (expected valid ready)
     :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (phase 3)
                             (upstream-fail 0) (fail 0) (stream-fail 0) (engine-fail 0) (clear 0)
                             (locked 1) (start 0) (activation 0) (activation-error 0)
                             (weight-error 0) (result-error 0) (retire-error 0))
     :unsigned-byte-hyps t :output-vars (next-expected)
     :hyp (< expected 8191)
     :concl (equal next-expected (+ expected (if (and (equal valid 1) (equal ready 1)) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-wrapper-advances-next-row-on-its-output-handshake
     :svtv-spec-thmname fq468-projection-result-wrapper-counter-algebra
     :eliminate-override-vars :all :rule-classes nil)))
