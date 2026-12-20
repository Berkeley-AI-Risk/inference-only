(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

; The decoder supplies the pending CLEAR while a STEP is outstanding.
; CLEAR readiness is independent of the aggregate machine fault gate.
(defund fq565-uart-machine-service-from-shell (phase command pending active failed append-ready step-ready result)
  (let ((operation (if (and (equal phase 2) (equal pending 1)) 2 command))
        (live (and (equal active 1) (equal failed 0))))
    (list (case operation
            (0 (if live append-ready 0))
            (1 (if live step-ready 0))
            (2 1)
            (otherwise 0))
          (if live result 0))))

(defsvtv$ fq565-uart-shell-service-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label sample
    :overrides (("u_fixed_uart.state_q" phase :cond phase-c :output phase-seen)
                ("u_fixed_uart.command_q" command :cond command-c :output command-seen)
                ("u_fixed_uart.clear_pending_q" pending :cond pending-c :output pending-seen)
                ("u_machine.u_machine.machine_active" active :cond active-c :output active-seen)
                ("u_machine.u_machine.aggregate_fail" failed :cond failed-c :output failed-seen)
                ("u_machine.u_machine.u_token_shell.append_ready_o"
                 append-ready :cond append-ready-c :output append-ready-seen)
                ("u_machine.u_machine.u_token_shell.step_ready_o"
                 step-ready :cond step-ready-c :output step-ready-seen)
                ("u_machine.u_machine.u_token_shell.token_valid_o"
                 result :cond result-c :output result-seen))
    :outputs (("u_fixed_uart.cmd_ready_i" command-ready)
              ("u_fixed_uart.out_valid_i" result-valid)))))

(def-svtv-data-export fq565-uart-shell-service-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-uart-shell-service-ports fq565-uart-shell-service-data
     :svtv-spec fq565-uart-shell-service-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-shell-service-algebra
     :svtv fq565-uart-shell-service-ports :svtv-spec fq565-uart-shell-service-spec
     :input-vars () :spec-override-vars () :override-vars (phase command pending active failed append-ready step-ready result)
     :unsigned-byte-hyps t :output-vars (command-ready result-valid)
     :enable (fq565-uart-machine-service-from-shell)
     :concl (equal (list command-ready result-valid)
                   (fq565-uart-machine-service-from-shell phase command pending active failed append-ready step-ready result))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-all-uart-machine-service-samples-follow-the-guarded-shell
     :svtv-spec-thmname fq565-uart-shell-service-algebra
     :eliminate-override-vars :all :rule-classes nil)))
