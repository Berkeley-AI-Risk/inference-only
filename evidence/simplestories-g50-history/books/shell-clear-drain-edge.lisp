(in-package "SV")

(include-book "terminal-layer-five-shell-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-shell-clear-drain-ports ()
  (let* ((path "u_machine.u_machine.u_token_shell.")
         (reset (concatenate 'string path "rst_n"))
         (clear (concatenate 'string path "clear_i"))
         (controls '(("upstream_fault_i" upstream upstream-c upstream-seen nil)
                     ("child_fault" child child-c child-seen nil)
                     ("lock_fault" lock-fault lock-fault-c lock-fault-seen nil)
                     ("watchdog_fault" watchdog watchdog-c watchdog-seen nil)
                     ("public_protocol_fault" public-fault public-fault-c public-fault-seen nil)
                     ("private_protocol_fault" private-fault private-fault-c private-fault-seen nil)
                     ("embed_busy" embedding embedding-c embedding-seen nil)
                     ("rms_busy" rms rms-c rms-seen nil)
                     ("argmax_busy" head head-c head-seen nil)
                     ("private_layer_busy_i" layers layers-c layers-seen nil)
                     ("cleared_prefixes_match" match match-c match-seen nil)))
         (registers '(("state_q" phase phase-c phase-seen next-phase)
                      ("ddr_owner_q" owner owner-c owner-seen next-owner)
                      ("fail_q" fail fail-c fail-seen next-fail)
                      ("tape_count_q" tape tape-c tape-seen next-tape)
                      ("committed_count_q" committed committed-c committed-seen next-committed)
                      ("replay_position_q" position position-c position-seen next-position)
                      ("last_hidden_valid_q" hidden hidden-c hidden-seen next-hidden))))
    `(defsvtv$ fq468-shell-clear-drain-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     (,clear clear-low :cond clear-low-c :output clear-low-seen)
                     ,@(fq468-kv-hash-register-ports path controls nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "append_ready_o") append-ready)
                   (,(concatenate 'string path "step_ready_o") step-ready)
                   (,(concatenate 'string path "token_valid_o") token-valid)
                   (,(concatenate 'string path "busy_o") busy)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,clear clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq468-define-shell-clear-drain-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-shell-clear-drain-data)
 (make-event
  '(def-svtv-refinement fq468-shell-clear-drain-ports fq468-shell-clear-drain-data
     :svtv-spec fq468-shell-clear-drain-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-clear-drain-algebra
     :svtv fq468-shell-clear-drain-ports :svtv-spec fq468-shell-clear-drain-spec
     :input-vars () :spec-override-vars () :override-vars (owner embedding rms head layers match)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (phase 23) (fail 0)
                             (upstream 0) (child 0) (lock-fault 0) (watchdog 0)
                             (public-fault 0) (private-fault 0)
                             (tape 0) (committed 0) (position 0) (hidden 0))
     :unsigned-byte-hyps t
     :output-vars (append-ready step-ready token-valid busy next-phase next-owner next-fail
                   next-tape next-committed next-position next-hidden)
     :concl (let* ((retire (equal embedding 0))
                   (drained (and retire (equal rms 0) (equal head 0) (equal layers 0)))
                   (success (and drained (equal match 1)))
                   (fault (and drained (equal match 0))))
              (and (equal append-ready 0) (equal step-ready 0) (equal token-valid 0) (equal busy 1)
                   (equal next-phase (cond (success 0) (fault 31) (t 23)))
                   (equal next-owner (if (or success (and (equal owner 1) retire)) 0 owner))
                   (equal next-fail (if fault 1 0))
                   (equal next-tape 0) (equal next-committed 0)
                   (equal next-position 0) (equal next-hidden 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-clear-drain-releases-an-empty-prefix-only-after-all-owners-retire
     :svtv-spec-thmname fq468-shell-clear-drain-algebra
     :eliminate-override-vars :all :rule-classes nil)))
