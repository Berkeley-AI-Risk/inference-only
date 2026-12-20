(in-package "SV")

(include-book "uart-request-refusal-effects" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

; Control records contain the bridge phase, command, pending CLEAR,
; recovery CLEAR, and response byte index, in that order.
(defund fq565-uart-bridge-control-step
    (control command-ready result-valid tx-ready rx-valid byte index crc opcode low high)
  (b* (((list phase command pending recovery response-index) control)
       (last-byte (and (equal rx-valid 1) (equal index 4))))
    (case phase
      (0 (cond ((not last-byte) control)
               ((fq565-uart-request-refusal-code byte crc opcode low high 0)
                (list 3 command pending recovery 0))
               (t (list 1 opcode pending recovery response-index))))
      (1 (cond ((equal command-ready 1)
                (if (equal command 1)
                    (list 2 command pending 0 response-index)
                  (list 3 command (if (equal command 2) 0 pending) 0 0)))
               ((equal recovery 0) (list 3 command pending recovery 0))
               (t control)))
      (2 (cond ((and (equal pending 1) (equal command-ready 1))
                (list 3 command 0 recovery 0))
               ((equal result-valid 1) (list 3 command pending recovery 0))
               ((and (equal pending 0) last-byte
                     (fq565-uart-waiting-clear-request-p byte crc opcode low high 0))
                (list 2 command 1 recovery response-index))
               (t control)))
      (3 (cond ((not (equal tx-ready 1)) control)
               ((equal response-index 4) (list 4 command pending recovery response-index))
               (t (list 3 command pending recovery (loghead 3 (+ 1 response-index))))))
      (4 (cond ((not (equal tx-ready 1)) control)
               ((equal pending 1) (list 1 2 pending 1 response-index))
               (t (list 0 command pending recovery response-index))))
      (otherwise control))))

(defmacro fq565-define-uart-bridge-control-ports ()
  (let* ((path "u_fixed_uart.")
         (inputs '(("cmd_ready_i" command-ready command-ready-c command-ready-seen nil)
                   ("out_valid_i" result-valid result-valid-c result-valid-seen nil)
                   ("tx_ready" tx-ready tx-ready-c tx-ready-seen nil)
                   ("rx_valid" rx-valid rx-valid-c rx-valid-seen nil)
                   ("rx_byte" byte byte-c byte-seen nil)
                   ("request_index_q" index index-c index-seen nil)
                   ("request_crc_q" crc crc-c crc-seen nil)
                   ("request_unknown" unknown unknown-c unknown-seen nil)
                   ("request_opcode_q" opcode opcode-c opcode-seen nil)
                   ("request_token_low_q" low low-c low-seen nil)
                   ("request_token_high_q" high high-c high-seen nil)))
         (registers '(("state_q" phase phase-c phase-seen next-phase)
                      ("command_q" command command-c command-seen next-command)
                      ("clear_pending_q" pending pending-c pending-seen next-pending)
                      ("recovery_clear_q" recovery recovery-c recovery-seen next-recovery)
                      ("response_index_q" response-index response-index-c response-index-seen next-response-index))))
    `(defsvtv$ fq565-uart-bridge-control-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low))
         :overrides ,(append (fq468-kv-hash-register-ports path inputs nil)
                             (fq468-kv-hash-register-ports path registers nil)))
        (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq565-define-uart-bridge-control-ports)
(def-svtv-data-export fq565-uart-bridge-control-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-uart-bridge-control-ports fq565-uart-bridge-control-data
     :svtv-spec fq565-uart-bridge-control-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-bridge-control-live-algebra
     :svtv fq565-uart-bridge-control-ports :svtv-spec fq565-uart-bridge-control-spec
     :input-vars () :spec-override-vars ()
     :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :override-vars (phase command pending recovery response-index command-ready result-valid tx-ready
                     rx-valid byte index crc opcode low high)
     :override-var-bindings ((unknown 0))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-command next-pending next-recovery next-response-index)
     :enable (fq565-uart-bridge-control-step fq565-uart-request-refusal-code fq565-uart-waiting-clear-request-p)
     :concl (equal (list next-phase next-command next-pending next-recovery next-response-index)
                   (fq565-uart-bridge-control-step
                    (list phase command pending recovery response-index)
                    command-ready result-valid tx-ready rx-valid byte index crc opcode low high))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-uart-bridge-control-follows-receive-and-service-samples
     :svtv-spec-thmname fq565-uart-bridge-control-live-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-bridge-control-reset-algebra
     :svtv fq565-uart-bridge-control-ports :svtv-spec fq565-uart-bridge-control-spec
     :input-vars (rst-after) :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-command next-pending next-recovery next-response-index)
     :concl (equal (list next-phase next-command next-pending next-recovery next-response-index)
                   '(0 0 0 0 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-board-reset-initializes-all-uart-bridge-control-registers
     :svtv-spec-thmname fq565-uart-bridge-control-reset-algebra
     :eliminate-override-vars :all :rule-classes nil)))
