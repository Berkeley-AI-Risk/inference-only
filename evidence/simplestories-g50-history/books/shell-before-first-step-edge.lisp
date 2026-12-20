(in-package "SV")

(include-book "shell-tape-visible-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defmacro fq565-define-shell-before-step-ports ()
  (let* ((path "u_machine.u_machine.u_token_shell.")
         (reset (concatenate 'string path "rst_n"))
         (clear (concatenate 'string path "clear_i"))
         (controls '(("ddr_owner_q" owner owner-test owner-seen nil)
                     ("fail_q" fail fail-test fail-seen nil)
                     ("model_lock_i" locked locked-test locked-seen nil)
                     ("upstream_fault_i" upstream upstream-test upstream-seen nil)
                     ("child_fault" child child-test child-seen nil)
                     ("lock_fault" lock-fault lock-fault-test lock-fault-seen nil)
                     ("watchdog_fault" watchdog watchdog-test watchdog-seen nil)
                     ("public_protocol_fault" public-fault public-fault-test public-fault-seen nil)
                     ("private_protocol_fault" private-fault private-fault-test private-fault-seen nil)
                     ("committed_prefixes_match" matching matching-test matching-seen nil)
                     ("step_transfer" step-take step-take-test step-take-seen nil)))
         (registers '(("state_q" phase phase-test phase-seen next-phase))))
    `(defsvtv$ fq565-shell-before-step-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     (,clear clear-low :cond clear-low-c :output clear-low-seen)
                     ,@(fq468-kv-hash-register-ports path controls nil)
                     ,@(fq468-kv-hash-register-ports path registers nil)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,clear clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq565-define-shell-before-step-ports)
(def-svtv-data-export fq565-shell-before-step-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-shell-before-step-ports fq565-shell-before-step-data
     :svtv-spec fq565-shell-before-step-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-no-step-transfer-shell-phase-algebra
     :svtv fq565-shell-before-step-ports :svtv-spec fq565-shell-before-step-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase owner fail locked upstream child lock-fault watchdog public-fault private-fault matching)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (step-take 0))
     :unsigned-byte-hyps t :hyp (member-equal phase '(0 31))
     :output-vars (next-phase)
     :concl (member-equal next-phase '(0 31))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-without-a-step-transfer-the-shell-stays-idle-or-failed
     :svtv-spec-thmname fq565-no-step-transfer-shell-phase-algebra
     :eliminate-override-vars :all :rule-classes nil)))
