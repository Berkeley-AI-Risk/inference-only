(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-uart-command-result-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label low :inputs (("core_clk_i" 0))
    :overrides
    (("u_three_operations.token_valid_i" valid :cond valid-c :output valid-seen)
     ("u_three_operations.token_i" token :cond token-c :output token-seen)
     ("u_fixed_uart.out_ready_o" ready :cond ready-c :output ready-seen))
    :outputs
    (("u_fixed_uart.out_valid_i" uart-valid)
     ("u_fixed_uart.out_token_i" uart-token)
     ("u_three_operations.token_ready_o" token-ready)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-uart-command-result-data)
 (make-event
  '(def-svtv-refinement fq468-uart-command-result-ports fq468-uart-command-result-data
     :svtv-spec fq468-uart-command-result-spec :inclusive-overridekeys t
     :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-command-result-algebra
     :svtv fq468-uart-command-result-ports :svtv-spec fq468-uart-command-result-spec
     :input-vars () :spec-override-vars () :override-vars (valid token ready)
     :unsigned-byte-hyps t :output-vars (uart-valid uart-token token-ready)
     :concl (and (equal uart-valid valid)
                 (equal uart-token (if (equal valid 1) token 0))
                 (equal token-ready ready))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-uart-adapter-relays-the-exact-result-and-ready
     :svtv-spec-thmname fq468-uart-command-result-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defsvtv$ fq468-uart-guarded-result-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label low :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.machine_active" active :cond active-c :output active-seen)
     ("u_machine.u_machine.aggregate_fail" failed :cond fail-c :output failed-seen)
     ("u_machine.u_machine.u_token_shell.token_valid_o" valid :cond valid-c :output valid-seen)
     ("u_machine.u_machine.u_token_shell.token_o" token :cond token-c :output token-seen)
     ("u_fixed_uart.out_ready_o" ready :cond ready-c :output ready-seen))
    :outputs
    (("u_fixed_uart.out_valid_i" uart-valid)
     ("u_fixed_uart.out_token_i" uart-token)
     ("u_machine.u_machine.u_token_shell.token_ready_i" shell-ready)
     ("u_machine.u_machine.u_token_shell.token_transfer" shell-take)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-uart-guarded-result-data)
 (make-event
  '(def-svtv-refinement fq468-uart-guarded-result-ports fq468-uart-guarded-result-data
     :svtv-spec fq468-uart-guarded-result-spec :inclusive-overridekeys t
     :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-guarded-result-algebra
     :svtv fq468-uart-guarded-result-ports :svtv-spec fq468-uart-guarded-result-spec
     :input-vars () :spec-override-vars () :override-vars (active failed valid token ready)
     :unsigned-byte-hyps t :output-vars (uart-valid uart-token shell-ready shell-take)
     :concl (let ((live (and (equal active 1) (equal failed 0) (equal valid 1))))
              (and (equal uart-valid (if live 1 0))
                   (equal uart-token (if live token 0))
                   (equal shell-ready (if (equal active 1) ready 0))
                   (equal shell-take (if (and (equal active 1) (equal valid 1)) ready 0))
                   (implies (equal failed 0)
                            (equal shell-take (if live ready 0)))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-uart-live-result-transfer-is-the-same-shell-transfer
     :svtv-spec-thmname fq468-uart-guarded-result-algebra
     :eliminate-override-vars :all :rule-classes nil)))
