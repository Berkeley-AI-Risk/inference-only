(in-package "SV")

(include-book "terminal-layer-five-prefix-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-shell-prefix-admission-ports ()
  (let* ((path "u_machine.u_machine.u_token_shell.")
         (reset (concatenate 'string path "rst_n"))
         (clear (concatenate 'string path "clear_i"))
         (controls '(("append_valid_i" append append-c append-seen nil)
                     ("append_token_i" token token-c token-seen nil)
                     ("step_valid_i" step step-c step-seen nil)
                     ("model_lock_i" locked locked-c locked-seen nil)
                     ("upstream_fault_i" upstream upstream-c upstream-seen nil)
                     ("child_fault" child child-c child-seen nil)
                     ("lock_fault" lock-fault lock-fault-c lock-fault-seen nil)
                     ("watchdog_fault" watchdog watchdog-c watchdog-seen nil)
                     ("private_protocol_fault" private-fault private-fault-c private-fault-seen nil)
                     ("private_layer_committed_prefixes_i" prefixes prefixes-c prefixes-seen nil)
                     ("ddr_owner_q" owner owner-c owner-seen nil)))
         (registers '(("state_q" phase phase-c phase-seen next-phase)
                      ("fail_q" fail fail-c fail-seen next-fail)
                      ("tape_count_q" tape tape-c tape-seen next-tape)
                      ("committed_count_q" committed committed-c committed-seen next-committed)
                      ("replay_position_q" position position-c position-seen next-position)
                      ("last_hidden_valid_q" hidden hidden-c hidden-seen next-hidden))))
    `(defsvtv$ fq468-shell-prefix-admission-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     (,clear clear-low :cond clear-low-c :output clear-low-seen)
                     ,@(fq468-kv-hash-register-ports path controls nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "append_ready_o") append-ready)
                   (,(concatenate 'string path "step_ready_o") step-ready)
                   (,(concatenate 'string path "append_transfer") append-take)
                   (,(concatenate 'string path "step_transfer") step-take)
                   (,(concatenate 'string path "committed_prefixes_match") prefix-match)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,clear clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq468-define-shell-prefix-admission-ports)
(local (fgl::add-fgl-rewrite fq468-terminal-prefixes-match))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-shell-prefix-admission-data)
 (make-event
  '(def-svtv-refinement fq468-shell-prefix-admission-ports fq468-shell-prefix-admission-data
     :svtv-spec fq468-shell-prefix-admission-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-owned-idle-admission-algebra
     :svtv fq468-shell-prefix-admission-ports :svtv-spec fq468-shell-prefix-admission-spec
     :input-vars () :spec-override-vars () :override-vars (append token step prefixes tape committed position hidden)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (locked 1) (phase 0) (owner 0)
                             (upstream 0) (child 0) (lock-fault 0) (watchdog 0) (private-fault 0) (fail 0))
     :unsigned-byte-hyps t
     :hyp (< token 4019)
     :output-vars (append-ready step-ready append-take step-take prefix-match
                   next-phase next-fail next-tape next-committed next-position next-hidden)
     :concl
     (let* ((matching (fq468-terminal-prefixes-match 6 prefixes committed))
            (appending (equal append 1))
            (stepping (equal step 1))
            (replay (< committed tape))
            (can-append (and matching (not stepping) (< tape 2048)))
            (can-step (and matching (not appending) (< 0 tape) (<= tape 2048)
                           (or replay (equal hidden 1))))
            (append-fired (and appending can-append))
            (step-fired (and stepping can-step))
            (bad (or (not matching) (and appending stepping))))
       (and (equal prefix-match (if matching 1 0))
            (equal append-ready (if can-append 1 0))
            (equal step-ready (if can-step 1 0))
            (equal append-take (if append-fired 1 0))
            (equal step-take (if step-fired 1 0))
            (equal next-phase (cond (bad 31) (step-fired (if replay 1 11)) (t 0)))
            (equal next-fail (if bad 1 0))
            (implies (not bad)
                     (and (equal next-tape (if append-fired (+ 1 tape) tape))
                          (equal next-committed committed)
                          (equal next-position (if step-fired committed position))
                          (equal next-hidden hidden)))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-idle-shell-admits-append-or-step-using-its-actual-prefix
     :svtv-spec-thmname fq468-shell-owned-idle-admission-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-clear-invalidates-the-logical-prefix-algebra
     :svtv fq468-shell-prefix-admission-ports :svtv-spec fq468-shell-prefix-admission-spec
     :input-vars () :spec-override-vars () :override-vars (phase tape committed prefixes locked)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 1) (clear-rise 1) (upstream 0) (child 0)
                             (lock-fault 0) (watchdog 0) (private-fault 0) (fail 0))
     :unsigned-byte-hyps t
     :hyp (implies (and (equal phase 0) (equal locked 1))
                   (fq468-terminal-prefixes-match 6 prefixes committed))
     :output-vars (append-ready step-ready append-take step-take
                   next-phase next-fail next-tape next-committed next-position next-hidden)
     :concl (and (equal append-ready 0) (equal step-ready 0)
                 (equal append-take 0) (equal step-take 0)
                 (equal next-phase 23) (equal next-fail 0)
                 (equal next-tape 0) (equal next-committed 0)
                 (equal next-position 0) (equal next-hidden 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-clear-invalidates-the-visible-tape-prefix-and-awaits-drain
     :svtv-spec-thmname fq468-shell-clear-invalidates-the-logical-prefix-algebra
     :eliminate-override-vars :all :rule-classes nil)))
