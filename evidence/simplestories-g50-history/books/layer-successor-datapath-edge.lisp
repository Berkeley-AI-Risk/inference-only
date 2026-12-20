(in-package "SV")

(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-successor-datapath-ports ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_datapath.")
         (reset (concatenate 'string path "rst_n"))
         (controls '(("clear_i" clear clear-c clear-seen nil)
                     ("fault_q" fault fault-c fault-seen nil)
                     ("model_lock_i" locked locked-c lock-seen nil)
                     ("upstream_fault_i" upstream upstream-c upstream-seen nil)
                     ("child_fault" child child-c child-seen nil)
                     ("transaction_seen_q" owned owned-c owned-seen nil)
                     ("transaction_position_q" position position-c position-seen nil)
                     ("private_stage_valid_i" issue issue-c issue-seen nil)
                     ("private_head_start_valid_i" head head-c head-seen nil)
                     ("private_stage_i" stage stage-c stage-seen nil)
                     ("private_layer_i" layer layer-c layer-seen nil)
                     ("private_position_i" requested-position request-position-c request-position-seen nil)
                     ("kv_commit_ready" commit-ready commit-ready-c commit-ready-seen nil)))
         (registers '(("engine_state_q" engine engine-c engine-seen next-engine)
                      ("expected_layer_q" expected-layer expected-layer-c expected-layer-seen next-expected-layer)
                      ("expected_stage_q" expected-stage expected-stage-c expected-stage-seen next-expected-stage)
                      ("current_stage_q" current-stage current-stage-c current-stage-seen next-current-stage)
                      ("current_layer_q" current-layer current-layer-c current-layer-seen next-current-layer)
                      ("current_position_q" current-position current-position-c current-position-seen next-current-position)
                      ("stage_done_q" done done-c done-seen next-done)
                      ("input_index_q" row row-c row-seen next-row)
                      ("input_done_q" input-done input-done-c input-done-seen next-input-done)
                      ("hidden_read_valid_q" read-pending read-pending-c read-pending-seen next-read-pending))))
    `(defsvtv$ fq468-successor-datapath-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     ,@(fq468-kv-hash-register-ports path controls nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "private_stage_ready_o") stage-ready)
                   (,(concatenate 'string path "kv_commit_valid") commit-valid)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,(concatenate 'string path "clear_i") clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq468-define-successor-datapath-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-successor-datapath-data)
 (make-event
  '(def-svtv-refinement fq468-successor-datapath-ports fq468-successor-datapath-data
     :svtv-spec fq468-successor-datapath-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-successor-datapath-stage-issue-algebra
     :svtv fq468-successor-datapath-ports :svtv-spec fq468-successor-datapath-spec
     :input-vars () :spec-override-vars ()
     :override-vars (stage layer position expected-stage expected-layer requested-position)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear 0) (clear-rise 0) (fault 0) (locked 1) (upstream 0) (child 0)
                             (engine 0) (owned 1) (issue 1) (head 0) (done 0))
     :unsigned-byte-hyps t
     :hyp (and (member-equal stage '(16 0)) (< layer 6)
               (equal stage expected-stage) (equal layer expected-layer) (equal requested-position position))
     :output-vars (stage-ready next-engine next-current-stage next-current-layer next-current-position
                   next-done next-row next-input-done next-read-pending)
     :concl (and (equal stage-ready 1) (equal next-engine (if (equal stage 16) 7 1))
                 (equal next-current-stage stage) (equal next-current-layer layer)
                 (equal next-current-position position) (equal next-done 0)
                 (equal next-row 0) (equal next-input-done 0) (equal next-read-pending 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-successor-datapath-admits-commit-and-rms-for-the-owned-position
     :svtv-spec-thmname fq468-successor-datapath-stage-issue-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-successor-datapath-commit-offer-algebra
     :svtv fq468-successor-datapath-ports :svtv-spec fq468-successor-datapath-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset-low 1) (clear 0) (fault 0) (engine 7))
     :output-vars (commit-valid) :concl (equal commit-valid 1)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-successor-datapath-offers-commit-before-ready
     :svtv-spec-thmname fq468-successor-datapath-commit-offer-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-successor-datapath-commit-retire-algebra
     :svtv fq468-successor-datapath-ports :svtv-spec fq468-successor-datapath-spec
     :input-vars () :spec-override-vars () :override-vars (current-layer expected-stage expected-layer commit-ready)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear 0) (clear-rise 0) (fault 0) (locked 1) (upstream 0) (child 0)
                             (engine 7))
     :unsigned-byte-hyps t :hyp (< current-layer 5)
     :output-vars (commit-valid next-engine next-done next-expected-stage next-expected-layer)
     :concl (and (equal commit-valid 1)
                 (if (equal commit-ready 1)
                     (and (equal next-engine 0) (equal next-done 1) (equal next-expected-stage 0)
                          (equal next-expected-layer (+ 1 current-layer)))
                   (and (equal next-engine 7) (equal next-done 0) (equal next-expected-stage expected-stage)
                        (equal next-expected-layer expected-layer))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-successor-datapath-commit-retirement-opens-the-next-layer
     :svtv-spec-thmname fq468-successor-datapath-commit-retire-algebra
     :eliminate-override-vars :all :rule-classes nil)))
