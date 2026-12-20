(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-uart-clear-frame-ports :design *g50-board-design*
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
               ("u_fixed_uart.request_token_high_q" token-high :cond token-high-c :output token-high-seen)
               ("u_fixed_uart.clear_pending_q" pending :cond pending-c :output pending-seen)
               ("u_fixed_uart.out_valid_i" result :cond result-c :output result-seen))
   :outputs (("reset_n_i" rst-low-seen)))
  (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise))
   :outputs (("reset_n_i" rst-rise-seen)))
  (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
   :outputs (("reset_n_i" rst-after-seen)
             ("u_fixed_uart.clear_command_o" next-clear)
             ("u_machine.u_kv_integrity.clear_i" next-guard-clear)
             ("u_machine.u_boundary.core_clear_active" next-ddr-clear)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-uart-clear-frame-data)
 (make-event
  '(def-svtv-refinement fq468-uart-clear-frame-ports fq468-uart-clear-frame-data
     :svtv-spec fq468-uart-clear-frame-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-clear-frame-algebra
     :svtv fq468-uart-clear-frame-ports :svtv-spec fq468-uart-clear-frame-spec
     :input-vars (rst-low rst-rise rst-after) :spec-override-vars ()
     :override-vars (phase valid byte index crc unknown opcode token-low token-high pending result)
     :unsigned-byte-hyps t :output-vars (next-clear next-guard-clear next-ddr-clear)
     :hyp (and (equal rst-low 1) (equal rst-rise 1) (equal rst-after 1)
               (equal valid 1) (equal index 4) (equal unknown 0) (equal byte crc)
               (equal opcode 2) (equal token-low 0) (equal token-high 0)
               (or (equal phase 0) (and (equal phase 2) (equal pending 0) (equal result 0))))
     :concl (and (equal next-clear 1) (equal next-guard-clear 1) (equal next-ddr-clear 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-crc-valid-clear-byte-asserts-the-board-guard-and-ddr-clear
     :svtv-spec-thmname fq468-uart-clear-frame-algebra
     :eliminate-override-vars :all :rule-classes nil)))
