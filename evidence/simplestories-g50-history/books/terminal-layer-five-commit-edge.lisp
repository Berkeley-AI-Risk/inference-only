(in-package "SV")

(include-book "layer-successor-sequence-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-datapath-commit-ports ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_datapath.")
         (reset (concatenate 'string path "rst_n"))
         (wires '(("clear_i" clear clear-c clear-seen nil)
                  ("model_lock_i" locked locked-c lock-seen nil)
                  ("fault_q" fault fault-c fault-seen nil)
                  ("upstream_fault_i" upstream upstream-c upstream-seen nil)
                  ("child_fault" child child-c child-seen nil)
                  ("kv_commit_ready" ready ready-c ready-seen nil)
                  ("current_stage_q" stage stage-c stage-seen nil)
                  ("current_layer_q" layer layer-c layer-seen nil)
                  ("current_position_q" position position-c position-seen nil)))
         (registers '(("engine_state_q" engine engine-c engine-seen next-engine)
                      ("stage_done_q" done done-c done-seen next-done)
                      ("expected_stage_q" expected-stage expected-stage-c expected-stage-seen next-expected-stage)
                      ("expected_layer_q" expected-layer expected-layer-c expected-layer-seen next-expected-layer)
                      ("transaction_seen_q" owned owned-c owned-seen next-owned))))
    `(defsvtv$ fq468-terminal-datapath-commit-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     ,@(fq468-kv-hash-register-ports path wires nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "kv_commit_valid") valid)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,(concatenate 'string path "clear_i") clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq468-define-terminal-datapath-commit-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-terminal-datapath-commit-data)
 (make-event
  '(def-svtv-refinement fq468-terminal-datapath-commit-ports fq468-terminal-datapath-commit-data
     :svtv-spec fq468-terminal-datapath-commit-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-datapath-commit-algebra
     :svtv fq468-terminal-datapath-commit-ports :svtv-spec fq468-terminal-datapath-commit-spec
     :input-vars () :spec-override-vars () :override-vars (ready expected-stage expected-layer)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear 0) (clear-rise 0)
                             (locked 1) (fault 0) (upstream 0) (child 0)
                             (engine 7) (stage 16) (layer 5) (owned 1))
     :unsigned-byte-hyps t
     :output-vars (valid next-engine next-done next-expected-stage next-expected-layer next-owned)
     :concl (let ((take (equal ready 1)))
              (and (equal valid 1) (equal next-engine (if take 0 7))
                   (equal next-done (if take 1 0)) (equal next-owned (if take 0 1))
                   (equal next-expected-stage (if take 0 expected-stage))
                   (equal next-expected-layer (if take 0 expected-layer))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-five-physical-commit-retires-the-owned-transaction
     :svtv-spec-thmname fq468-terminal-datapath-commit-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-sequence-commit-algebra
     :svtv fq468-successor-sequence-ports :svtv-spec fq468-successor-sequence-spec
     :input-vars () :spec-override-vars () :override-vars (phase position ready retired)
     :override-var-bindings ((rst 1) (rst-rise 1) (rst-after 1) (clear 0) (clear-rise 0)
                             (fault 0) (sticky 0) (stage 16) (layer 5))
     :unsigned-byte-hyps t :hyp (member-equal phase '(2 3))
     :output-vars (issue-valid issue-stage issue-layer issue-position next-phase next-stage next-layer next-position)
     :concl (and (equal issue-valid (if (equal phase 2) 1 0))
                 (equal issue-stage 16) (equal issue-layer 5) (equal issue-position position)
                 (equal next-phase (if (equal phase 2) (if (equal ready 1) 3 2) (if (equal retired 1) 5 3)))
                 (equal next-stage 16) (equal next-layer 5) (equal next-position position))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-five-sequencer-finishes-only-after-the-terminal-commit
     :svtv-spec-thmname fq468-terminal-sequence-commit-algebra
     :eliminate-override-vars :all :rule-classes nil)))
