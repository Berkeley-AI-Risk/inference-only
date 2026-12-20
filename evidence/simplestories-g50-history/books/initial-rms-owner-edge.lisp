(in-package "SV")

(include-book "layer-successor-datapath-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defmacro fq565-define-initial-rms-ports ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_datapath.")
         (reset (concatenate 'string path "rst_n"))
         (clear (concatenate 'string path "clear_i"))
         (lock (concatenate 'string path "model_lock_i"))
         (child (concatenate 'string path "child_fault"))
         (upstream (concatenate 'string path "upstream_fault_i"))
         (controls '(("private_stage_valid_i" issue issue-c issue-seen nil)
                     ("private_head_start_valid_i" head head-c head-seen nil)
                     ("private_stage_i" stage stage-c stage-seen nil)
                     ("private_layer_i" layer layer-c layer-seen nil)
                     ("private_position_i" position position-c position-seen nil)
                     ("private_initial_exponent_i" exponent exponent-c exponent-seen nil)))
         (registers '(("engine_state_q" engine engine-c engine-seen next-engine)
                      ("fault_q" fault fault-c fault-seen next-fault)
                      ("expected_stage_q" expected-stage expected-stage-c expected-stage-seen next-expected-stage)
                      ("expected_layer_q" expected-layer expected-layer-c expected-layer-seen next-expected-layer)
                      ("transaction_seen_q" owner owner-c owner-seen next-owner)
                      ("transaction_position_q" owned-position owned-position-c owned-position-seen next-owned-position)
                      ("hidden_exponent_q" hidden-exponent hidden-exponent-c hidden-exponent-seen next-hidden-exponent)
                      ("current_stage_q" current-stage current-stage-c current-stage-seen next-current-stage)
                      ("current_layer_q" current-layer current-layer-c current-layer-seen next-current-layer)
                      ("current_position_q" current-position current-position-c current-position-seen next-current-position)
                      ("stage_done_q" done done-c done-seen next-done)
                      ("service_start_seen_q" started started-c started-seen next-started)
                      ("input_index_q" row row-c row-seen next-row)
                      ("input_done_q" input-done input-done-c input-done-seen next-input-done)
                      ("hidden_read_valid_q" pending pending-c pending-seen next-pending))))
    `(defsvtv$ fq565-initial-rms-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond rl-c :output reset-low-seen)
                     (,clear clear-low :cond cl-c :output clear-low-seen)
                     (,lock lock-low :cond ll-c :output lock-low-seen)
                     (,child child-low :cond chl-c :output child-low-seen)
                     (,upstream upstream-low :cond ul-c :output upstream-low-seen)
                     ,@(fq468-kv-hash-register-ports path controls nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "private_stage_ready_o") ready)
                   (,(concatenate 'string path "stage_accept") accepted)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond rr-c :output reset-rise-seen)
                     (,clear clear-rise :cond cr-c :output clear-rise-seen)
                     (,lock lock-rise :cond lr-c :output lock-rise-seen)
                     (,child child-rise :cond chr-c :output child-rise-seen)
                     (,upstream upstream-rise :cond ur-c :output upstream-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond ra-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq565-define-initial-rms-ports)
(def-svtv-data-export fq565-initial-rms-data)

(defmacro fq565-prove-initial-rms-edge (algebra theorem variables bindings outputs conclusion)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq565-initial-rms-ports :svtv-spec fq565-initial-rms-spec
         :input-vars () :spec-override-vars () :override-vars ,variables
         :unsigned-byte-hyps t
         :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                                 (lock-low 1) (lock-rise 1) (child-low 0) (child-rise 0)
                                 (upstream-low 0) (upstream-rise 0) (fault 0)
                                 ,@bindings)
         :output-vars ,outputs :concl ,conclusion))
     (make-event
      '(def-svtv-to-fsm-thm ,theorem :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-initial-rms-ports fq565-initial-rms-data
     :svtv-spec fq565-initial-rms-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq565-prove-initial-rms-edge
  fq565-initial-rms-sampled-clear-algebra
  fq565-g50-sampled-clear-empties-the-initial-rms-owner
  (clear-rise) ((clear-low 1))
  (next-engine next-fault next-expected-stage next-expected-layer
   next-owner next-owned-position next-done)
  (equal (list next-engine next-fault next-expected-stage next-expected-layer
               next-owner next-owned-position next-done)
         '(0 0 0 0 0 0 0)))
 (fq565-prove-initial-rms-edge
  fq565-initial-rms-no-offer-algebra
  fq565-g50-no-stage-or-head-offer-holds-the-empty-initial-rms-owner
  ()
  ((clear-low 0) (clear-rise 0) (engine 0) (done 0) (owner 0) (owned-position 0)
   (expected-stage 0) (expected-layer 0) (issue 0) (head 0))
  (next-engine next-fault next-expected-stage next-expected-layer
   next-owner next-owned-position next-done)
  (equal (list next-engine next-fault next-expected-stage next-expected-layer
               next-owner next-owned-position next-done)
         '(0 0 0 0 0 0 0)))
 (fq565-prove-initial-rms-edge
  fq565-initial-rms-stage-accept-algebra
  fq565-g50-initial-rms-acceptance-latches-the-first-position-and-exponent
  (position exponent)
  ((clear-low 0) (clear-rise 0) (engine 0) (done 0) (owner 0)
   (expected-stage 0) (expected-layer 0) (issue 1) (head 0) (stage 0) (layer 0))
  (ready accepted next-engine next-fault next-owner next-owned-position next-hidden-exponent
   next-current-stage next-current-layer next-current-position next-done next-started
   next-row next-input-done next-pending)
  (and (equal (list ready accepted next-engine next-fault next-owner) '(1 1 1 0 1))
       (equal next-owned-position position)
       (equal next-current-position position)
       (equal next-hidden-exponent exponent)
       (equal (list next-current-stage next-current-layer next-done next-started
                    next-row next-input-done next-pending)
              '(0 0 0 0 0 0 0)))))
