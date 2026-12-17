(in-package "SV")
(include-book "g50-elaboration" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The outputs are the actual receiving pins of the two working RAMs.
(defsvtv$ g50-paired-ram-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst :hold t))
   :overrides
   (("u_machine.u_machine.u_six_layers.u_datapath.engine_state_q" mode :cond mode-c :output mode-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.current_stage_q" stage :cond stage-c :output stage-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.rope_phase_q" rope :cond rope-c :output rope-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.rst_n" local-reset :cond local-c :output local-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.clear_i" clear :cond clear-c :output clear-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.fault_q" fault :cond fault-c :output fault-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.service_start_seen_q" started :cond started-c :output started-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.input_done_q" done :cond done-c :output done-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.kv_read_valid_q" pending :cond pending-c :output pending-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.input_index_q" row :cond row-c :output row-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_value_state.private_read_data_o" prior-v :cond prior-c :output prior-seen))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.u_key_state.private_read_enable_i" k-enable)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_value_state.private_read_enable_i" v-enable)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_key_state.private_read_address_i" k-address)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_value_state.private_read_address_i" v-address)))
  (:label rise :inputs (("core_clk_i" 1))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.rst_n" local-at-rise)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_value_state.private_read_enable_i" v-at-rise)))
  (:label after :inputs (("core_clk_i" 0))
   :outputs (("u_machine.u_machine.u_six_layers.u_datapath.u_value_state.private_read_data_o" next-v)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export g50-reset-ram-data)
 (make-event '(def-svtv-refinement g50-paired-ram-edge g50-reset-ram-data
                  :svtv-spec g50-paired-ram-spec :inclusive-overridekeys t
                  :fsm g50-candidate-board-fsm :define-fsm t))

 (make-event '(def-svtv-generalized-thm g50-reset-dominates-the-physical-v-enable
    :svtv g50-paired-ram-edge :svtv-spec g50-paired-ram-spec :unsigned-byte-hyps t
    :input-vars (rst) :spec-override-vars () :override-vars ()
    :output-vars (local-seen v-enable local-at-rise v-at-rise)
    :hyp (equal rst 0)
    :concl (and (equal local-seen 0) (equal v-enable 0)
                (equal local-at-rise 0) (equal v-at-rise 0))))
 (make-event '(def-svtv-to-fsm-thm c070-g50-asserted-wrapper-reset-disables-the-physical-v-read-from-arbitrary-state
    :svtv-spec-thmname g50-reset-dominates-the-physical-v-enable
    :eliminate-override-vars :all :rule-classes nil))

 (make-event '(def-svtv-generalized-thm g50-the-v-register-holds-on-the-reset-clock
    :svtv g50-paired-ram-edge :svtv-spec g50-paired-ram-spec :unsigned-byte-hyps t
    :input-vars (rst) :spec-override-vars () :override-vars (prior-v)
    :output-vars (next-v)
    :hyp (equal rst 0)
    :concl (equal next-v prior-v)))
 (make-event '(def-svtv-to-fsm-thm c070-g50-reset-preserves-any-defined-v-read-register-with-arbitrary-ram
    :svtv-spec-thmname g50-the-v-register-holds-on-the-reset-clock
    :eliminate-override-vars :all :rule-classes nil))

 (make-event '(def-svtv-generalized-thm g50-reset-disables-the-paired-k-request
    :svtv g50-paired-ram-edge :svtv-spec g50-paired-ram-spec :unsigned-byte-hyps t
    :input-vars (rst) :spec-override-vars () :override-vars (mode)
    :output-vars (k-enable v-enable)
    :hyp (and (equal rst 0) (equal mode 4))
    :concl (and (equal k-enable 0) (equal v-enable 0))))
 (make-event '(def-svtv-to-fsm-thm c070-g50-asserted-wrapper-reset-disables-the-stage-six-k-v-pair
    :svtv-spec-thmname g50-reset-disables-the-paired-k-request
    :eliminate-override-vars :all :rule-classes nil))

 (make-event '(def-svtv-generalized-thm g50-release-allows-the-same-paired-row
    :svtv g50-paired-ram-edge :svtv-spec g50-paired-ram-spec :unsigned-byte-hyps t
    :input-vars () :spec-override-vars ()
    :override-vars (local-reset mode clear fault started done pending row)
    :output-vars (k-enable v-enable k-address v-address)
    :hyp (and (equal local-reset 1) (equal mode 4) (equal clear 0) (equal fault 0)
              (equal started 1) (equal done 0) (equal pending 0))
    :concl (and (equal k-enable 1) (equal v-enable 1)
                (equal k-address (4vec-part-select 0 7 row))
                (equal v-address (4vec-part-select 0 7 row)))))
 (make-event '(def-svtv-to-fsm-thm c070-g50-a-live-stage-six-request-still-selects-one-common-physical-row
    :svtv-spec-thmname g50-release-allows-the-same-paired-row
    :eliminate-override-vars :all :rule-classes nil))

 (make-event '(def-svtv-generalized-thm g50-rope-uses-a-distinct-k-read
    :svtv g50-paired-ram-edge :svtv-spec g50-paired-ram-spec :unsigned-byte-hyps t
    :input-vars (rst) :spec-override-vars () :override-vars (mode stage rope clear fault)
    :output-vars (k-enable v-enable)
    :hyp (and (equal rst 0) (equal mode 3) (equal stage 5)
              (or (equal rope 9) (equal rope 11)) (equal clear 0) (equal fault 0))
    :concl (and (equal k-enable 1) (equal v-enable 0))))
 (make-event '(def-svtv-to-fsm-thm c070-g50-the-separate-k-rope-read-still-has-its-own-guard
    :svtv-spec-thmname g50-rope-uses-a-distinct-k-read
    :eliminate-override-vars :all :rule-classes nil))

 (make-event '(def-svtv-generalized-thm g50-local-clear-closes-the-working-ram-reads
    :svtv g50-paired-ram-edge :svtv-spec g50-paired-ram-spec :unsigned-byte-hyps t
    :input-vars () :spec-override-vars () :override-vars (clear)
    :output-vars (k-enable v-enable)
    :hyp (equal clear 1)
    :concl (and (equal k-enable 0) (equal v-enable 0))))
 (make-event '(def-svtv-to-fsm-thm c070-g50-the-datapath-clear-sample-suppresses-both-physical-k-v-reads
    :svtv-spec-thmname g50-local-clear-closes-the-working-ram-reads
    :eliminate-override-vars :all :rule-classes nil)))
