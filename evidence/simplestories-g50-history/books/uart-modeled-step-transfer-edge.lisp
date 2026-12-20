(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defund fq565-uart-modeled-shell-step-transfer (phase command active shell-ready)
  (if (and (equal phase 1) (equal command 1) (equal active 1) (equal shell-ready 1))
      1
    0))

(defsvtv$ fq565-uart-step-transfer-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label sample
    :overrides (("u_fixed_uart.state_q" phase :cond phase-c :output phase-seen)
                ("u_fixed_uart.command_q" command :cond command-c :output command-seen)
                ("u_fixed_uart.clear_pending_q" pending :cond pending-c :output pending-seen)
                ("u_machine.u_machine.machine_active" active :cond active-c :output active-seen)
                ("u_machine.u_machine.u_token_shell.step_ready_o"
                 shell-ready :cond ready-c :output shell-ready-seen))
    :outputs (("u_machine.u_machine.u_token_shell.step_transfer" shell-step-transfer)))))

(def-svtv-data-export fq565-uart-step-transfer-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-uart-step-transfer-ports fq565-uart-step-transfer-data
     :svtv-spec fq565-uart-step-transfer-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-route-shell-step-transfer-algebra
     :svtv fq565-uart-step-transfer-ports :svtv-spec fq565-uart-step-transfer-spec
     :input-vars () :spec-override-vars () :override-vars (phase command pending active shell-ready)
     :unsigned-byte-hyps t :output-vars (shell-step-transfer)
     :enable (fq565-uart-modeled-shell-step-transfer)
     :concl (equal shell-step-transfer (fq565-uart-modeled-shell-step-transfer phase command active shell-ready))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-uart-step-decode-and-shell-ready-determine-the-physical-step-transfer
     :svtv-spec-thmname fq565-uart-route-shell-step-transfer-algebra
     :eliminate-override-vars :all :rule-classes nil)))
