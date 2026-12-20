(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-uart-step-frame-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low))
   :overrides (("u_fixed_uart.state_q" phase :cond phase-c :output phase-seen)
               ("u_fixed_uart.rx_valid" valid :cond valid-c :output valid-seen)
               ("u_fixed_uart.rx_byte" byte :cond byte-c :output byte-seen)
               ("u_fixed_uart.request_index_q" index :cond index-c :output index-seen)
               ("u_fixed_uart.request_crc_q" crc :cond crc-c :output crc-seen)
               ("u_fixed_uart.request_unknown" unknown :cond unknown-c :output unknown-seen)
               ("u_fixed_uart.request_opcode_q" opcode :cond opcode-c :output opcode-seen)
               ("u_fixed_uart.request_token_low_q" token-low :cond token-low-c :output token-low-seen)
               ("u_fixed_uart.request_token_high_q" token-high :cond token-high-c :output token-high-seen)))
  (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
  (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
   :overrides (("u_machine.u_machine.machine_active" active :cond active-c :output active-seen))
   :outputs (("u_fixed_uart.state_q" next-phase)
             ("u_fixed_uart.command_q" next-command)
             ("u_machine.u_machine.u_token_shell.append_token_i" shell-token)
             ("u_machine.u_machine.u_token_shell.append_valid_i" shell-append)
             ("u_machine.u_machine.u_token_shell.step_valid_i" shell-step)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-uart-step-frame-data)
 (make-event
  '(def-svtv-refinement fq468-uart-step-frame-ports fq468-uart-step-frame-data
     :svtv-spec fq468-uart-step-frame-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-step-frame-algebra
     :svtv fq468-uart-step-frame-ports :svtv-spec fq468-uart-step-frame-spec
     :input-vars (rst-low rst-rise rst-after) :spec-override-vars ()
     :override-vars (phase valid byte index crc unknown opcode token-low token-high active)
     :unsigned-byte-hyps t :output-vars (next-phase next-command shell-token shell-append shell-step)
     :hyp (and (equal rst-low 1) (equal rst-rise 1) (equal rst-after 1)
               (equal phase 0) (equal valid 1) (equal index 4) (equal unknown 0) (equal byte crc)
               (equal opcode 1) (equal token-low 0) (equal token-high 0))
     :concl (and (equal next-phase 1) (equal next-command 1)
                 (equal shell-token 0) (equal shell-append 0) (equal shell-step active))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-crc-valid-uart-step-drives-the-physical-shell-offer
     :svtv-spec-thmname fq468-uart-step-frame-algebra
     :eliminate-override-vars :all :rule-classes nil)))
