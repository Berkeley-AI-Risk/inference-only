(in-package "SV")

(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; The wire protocol checks CRC, opcode and high padding before checking
; the command's token domain. A nil result denotes a well-formed request.
(defund fq565-uart-request-refusal-code (received expected opcode low high unknown)
  (let ((token (+ low (* 256 high))))
    (cond ((or (equal unknown 1) (not (equal received expected))
               (> high 15) (> opcode 2)) #xcf)
          ((and (equal opcode 0) (<= 4019 token)) #xc0)
          ((and (not (equal opcode 0)) (not (equal token 0))) (+ #xc0 opcode))
          (t nil))))

(defund fq565-uart-waiting-clear-request-p (received expected opcode low high unknown)
  (and (equal unknown 0) (equal received expected)
       (equal opcode 2) (equal low 0) (equal high 0)))

(defmacro fq565-define-uart-refusal-ports ()
  (let* ((bridge "u_fixed_uart.")
         (shell "u_machine.u_machine.u_token_shell.")
         (controls '(("state_q" phase phase-c phase-seen nil)
                     ("rx_valid" valid valid-c valid-seen nil)
                     ("rx_byte" received received-c received-seen nil)
                     ("request_index_q" index index-c index-seen nil)
                     ("request_crc_q" expected expected-c expected-seen nil)
                     ("request_unknown" unknown unknown-c unknown-seen nil)
                     ("request_opcode_q" opcode opcode-c opcode-seen nil)
                     ("request_token_low_q" low low-c low-seen nil)
                     ("request_token_high_q" high high-c high-seen nil)
                     ("clear_pending_q" pending pending-c pending-seen nil)
                     ("out_valid_i" result result-c result-seen nil))))
    `(defsvtv$ fq565-uart-refusal-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low))
         :overrides ,(fq468-kv-hash-register-ports bridge controls nil))
        (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
         :outputs
         ((,(concatenate 'string bridge "state_q") next-phase)
          (,(concatenate 'string bridge "request_index_q") next-index)
          (,(concatenate 'string bridge "clear_pending_q") next-pending)
          (,(concatenate 'string bridge "response_kind_q") next-kind)
          (,(concatenate 'string bridge "response_token_q") next-response-token)
          (,(concatenate 'string bridge "response_index_q") next-response-index)
          (,(concatenate 'string bridge "cmd_valid_o") next-command-valid)
          (,(concatenate 'string bridge "tx_valid") next-tx-valid)
          (,(concatenate 'string shell "append_valid_i") next-append)
          (,(concatenate 'string shell "step_valid_i") next-step)
          (,(concatenate 'string bridge "clear_command_o") next-clear)
          ("u_machine.u_kv_integrity.clear_i" next-guard-clear)
          ("u_machine.u_boundary.core_clear_active" next-ddr-clear)))))))

(fq565-define-uart-refusal-ports)

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrite fq565-uart-request-refusal-code))
 (local (fgl::add-fgl-rewrite fq565-uart-waiting-clear-request-p))
 (def-svtv-data-export fq565-uart-refusal-data)
 (make-event
  '(def-svtv-refinement fq565-uart-refusal-ports fq565-uart-refusal-data
     :svtv-spec fq565-uart-refusal-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-idle-rejects-the-invalid-fifth-byte
     :svtv fq565-uart-refusal-ports :svtv-spec fq565-uart-refusal-spec
     :input-vars () :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :spec-override-vars () :override-vars (received expected unknown opcode low high)
     :override-var-bindings ((phase 0) (valid 1) (index 4))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-index next-kind next-response-token next-response-index
                              next-command-valid next-tx-valid next-append next-step next-clear
                              next-guard-clear next-ddr-clear)
     :hyp (fq565-uart-request-refusal-code received expected opcode low high unknown)
     :concl (and (equal next-phase 3) (equal next-index 0)
                 (equal next-kind (fq565-uart-request-refusal-code received expected opcode low high unknown))
                 (equal next-response-token 0) (equal next-response-index 0)
                 (equal next-command-valid 0) (equal next-tx-valid 1)
                 (equal next-append 0) (equal next-step 0) (equal next-clear 0)
                 (equal next-guard-clear 0) (equal next-ddr-clear 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-a-refused-uart-request-selects-only-the-protocol-error-reply
     :svtv-spec-thmname fq565-uart-idle-rejects-the-invalid-fifth-byte
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-wait-only-admits-a-literal-checked-clear
     :svtv fq565-uart-refusal-ports :svtv-spec fq565-uart-refusal-spec
     :input-vars () :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :spec-override-vars () :override-vars (received expected unknown opcode low high)
     :override-var-bindings ((phase 2) (valid 1) (index 4) (pending 0) (result 0))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-index next-pending next-command-valid next-tx-valid
                              next-append next-step next-clear next-guard-clear next-ddr-clear)
     :hyp (not (fq565-uart-waiting-clear-request-p received expected opcode low high unknown))
     :concl (and (equal next-phase 2) (equal next-index 0) (equal next-pending 0)
                 (equal next-command-valid 0) (equal next-tx-valid 0)
                 (equal next-append 0) (equal next-step 0) (equal next-clear 0)
                 (equal next-guard-clear 0) (equal next-ddr-clear 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-the-outstanding-step-ignores-every-final-byte-except-a-valid-clear
     :svtv-spec-thmname fq565-uart-wait-only-admits-a-literal-checked-clear
     :eliminate-override-vars :all :rule-classes nil)))
