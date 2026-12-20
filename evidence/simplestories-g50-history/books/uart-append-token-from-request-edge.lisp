(in-package "SV")

(include-book "uart-request-refusal-effects" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defund fq565-uart-command-token-step
    (phase token pending tx-ready rx-valid byte index crc opcode low high)
  (cond ((and (equal phase 0) (equal rx-valid 1) (equal index 4)
              (not (fq565-uart-request-refusal-code byte crc opcode low high 0)))
         (logapp 8 low (loghead 4 high)))
        ((and (equal phase 4) (equal tx-ready 1) (equal pending 1)) 0)
        (t token)))

(defmacro fq565-define-uart-command-token-ports ()
  (let* ((path "u_fixed_uart.")
         (contacts '(("state_q" phase phase-c phase-seen nil)
                     ("clear_pending_q" pending pending-c pending-seen nil)
                     ("tx_ready" tx-ready tx-ready-c tx-ready-seen nil)
                     ("rx_valid" rx-valid rx-valid-c rx-valid-seen nil)
                     ("rx_byte" byte byte-c byte-seen nil)
                     ("request_index_q" index index-c index-seen nil)
                     ("request_crc_q" crc crc-c crc-seen nil)
                     ("request_unknown" unknown unknown-c unknown-seen nil)
                     ("request_opcode_q" opcode opcode-c opcode-seen nil)
                     ("request_token_low_q" low low-c low-seen nil)
                     ("request_token_high_q" high high-c high-seen nil)))
         (registers '(("command_token_q" token token-c token-seen next-token))))
    `(defsvtv$ fq565-uart-command-token-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low))
         :overrides ,(append (fq468-kv-hash-register-ports path contacts nil)
                             (fq468-kv-hash-register-ports path registers nil)))
        (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq565-define-uart-command-token-ports)
(def-svtv-data-export fq565-uart-command-token-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-uart-command-token-ports fq565-uart-command-token-data
     :svtv-spec fq565-uart-command-token-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-command-token-algebra
     :svtv fq565-uart-command-token-ports :svtv-spec fq565-uart-command-token-spec
     :input-vars () :spec-override-vars ()
     :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :override-vars (phase token pending tx-ready rx-valid byte index crc opcode low high)
     :override-var-bindings ((unknown 0))
     :unsigned-byte-hyps t :output-vars (next-token)
     :enable (fq565-uart-command-token-step fq565-uart-request-refusal-code)
     :concl (equal next-token (fq565-uart-command-token-step
                              phase token pending tx-ready rx-valid byte index crc opcode low high))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-the-uart-command-token-is-retained-or-decoded-from-the-request-fields
     :svtv-spec-thmname fq565-uart-command-token-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-command-token-reset-algebra
     :svtv fq565-uart-command-token-ports :svtv-spec fq565-uart-command-token-spec
     :input-vars (rst-after) :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0))
     :unsigned-byte-hyps t :output-vars (next-token)
     :concl (equal next-token 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-reset-initializes-the-uart-command-token-at-release
     :svtv-spec-thmname fq565-uart-command-token-reset-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defsvtv$ fq565-uart-native-append-token-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label sample
    :overrides (("u_fixed_uart.state_q" phase :cond phase-c :output phase-seen)
                ("u_fixed_uart.command_q" command :cond command-c :output command-seen)
                ("u_fixed_uart.command_token_q" token :cond token-c :output token-seen)
                ("u_fixed_uart.clear_pending_q" pending :cond pending-c :output pending-seen)
                ("u_machine.u_machine.machine_active" active :cond active-c :output active-seen)
                ("u_machine.u_machine.u_token_shell.append_ready_o"
                 ready :cond ready-c :output ready-seen))
    :outputs (("u_machine.u_machine.u_token_shell.append_valid_i" append-offer)
              ("u_machine.u_machine.u_token_shell.append_token_i" append-token)
              ("u_machine.u_machine.u_token_shell.append_transfer" append-take)))))

(def-svtv-data-export fq565-uart-native-append-token-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-uart-native-append-token-ports fq565-uart-native-append-token-data
     :svtv-spec fq565-uart-native-append-token-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-native-append-token-algebra
     :svtv fq565-uart-native-append-token-ports :svtv-spec fq565-uart-native-append-token-spec
     :input-vars () :spec-override-vars () :override-vars (phase command token pending active ready)
     :unsigned-byte-hyps t :output-vars (append-offer append-token append-take)
     :concl (let ((offered (and (equal phase 1) (equal command 0) (equal active 1))))
              (and (equal append-offer (if offered 1 0))
                   (equal append-take (if offered ready 0))
                   (implies offered (equal append-token token))))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-the-native-append-transfer-carries-the-uart-command-token
     :svtv-spec-thmname fq565-uart-native-append-token-algebra
     :eliminate-override-vars :all :rule-classes nil)))
