(in-package "SV")

(include-book "uart-lock-derived-step-selection" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-lock-derived-append-payload" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; Extend the sampled #565 receiver/parser/serializer model with the
; registered CLEAR sideband, three reply fields and the TX shift register.
; Service is (active failed append-ready step-ready token-valid generated).
(defconst *fq684-uart-initial*
  (list (list *fq565-uart-initial-with-serializer* 0) 0 '(0 0 0) 1023))

(defund fq684-uart-state-p (u)
  (b* (((list front clear (list kind payload crc) shift) u)
       ((list (list (list & & (list phase command pending recovery index))
                    (list busy ordinal timer)) token) front))
    (and (fq565-uart-with-command-token-defined-p front)
         (unsigned-byte-p 1 clear) (unsigned-byte-p 8 kind)
         (unsigned-byte-p 12 payload) (unsigned-byte-p 8 crc)
         (unsigned-byte-p 10 shift)
         (< phase 5) (< command 3) (< token 4019)
         (equal recovery 0) (< index 5) (< ordinal 10) (< timer 217)
         (implies (equal phase 2) (equal command 1))
         (implies (equal pending 1) (equal phase 2))
         (implies (equal busy 1) (or (equal phase 3) (equal phase 4)))
         (equal clear (if (or (and (equal phase 1) (equal command 2))
                              (and (equal phase 2) (equal pending 1))) 1 0)))))

(defund fq684-uart-crc (kind payload)
  (fq468-uart-crc-byte
   (fq468-uart-crc-byte (fq468-uart-crc-byte (fq468-uart-crc-byte 0 90) kind)
                         (loghead 8 payload))
   (logtail 8 payload)))

(defund fq684-uart-byte (kind payload crc index)
  (case index (0 90) (1 kind) (2 (loghead 8 payload)) (3 (logtail 8 payload))
        (otherwise crc)))

; Rejected requests and ACKs carry zero. A valid result takes priority
; over an arriving final CLEAR byte. A previously queued CLEAR wins.
(defund fq684-uart-response (receiver request control service generated reply)
  (b* (((list phase command pending & index) control)
       ((list ri crc opcode low high) request)
       ((list ready valid) service)
       ((list kind payload &) reply)
       (bad (fq565-uart-request-refusal-code (nth 4 receiver) crc opcode low high 0)))
    (case phase
      (0 (if (and (equal (nth 5 receiver) 1) (equal ri 4) bad)
             (list bad 0 0) reply))
      (1 (cond ((equal ready 0) (list (+ 192 command) 0 0))
               ((equal command 1) reply)
               (t (list (+ 128 command) 0 0))))
      (2 (cond ((equal pending 1) '(130 0 0))
               ((equal valid 1) (list 129 generated 0))
               (t reply)))
      (3 (if (equal index 0) (list kind payload (fq684-uart-crc kind payload)) reply))
      (otherwise reply))))

(defund fq684-uart-shift (control tx reply shift)
  (b* (((list phase & & & index) control)
       ((list busy ordinal timer) tx)
       ((list kind payload crc) reply))
    (cond ((equal busy 0)
           (if (equal phase 3) (+ 512 (* 2 (fq684-uart-byte kind payload crc index))) shift))
          ((and (equal timer 0) (not (equal ordinal 9))) (+ 512 (logtail 1 shift)))
          (t shift))))

(defund fq684-uart-clear (front)
  (b* (((list (list (list & & (list phase command pending & &)) &) &) front))
    (if (or (and (equal phase 1) (equal command 2))
            (and (equal phase 2) (equal pending 1))) 1 0)))

(defund fq684-uart-next (serial service u)
  (b* (((list front & reply shift) u)
       ((list (list (list receiver request control) tx) &) front)
       (machine (fq565-uart-shell-to-machine-service service (first front)))
       (next (fq565-uart-with-command-token-step serial service front)))
    (list next (fq684-uart-clear next)
          (fq684-uart-response receiver request control machine (nth 5 service) reply)
          (fq684-uart-shift control tx reply shift))))

; Distinguish native transfers from the outer service handshakes.
(defund fq684-uart-service (active failed append-ready step-ready shell-state locked shell-fail child generated clear)
  (list active failed append-ready step-ready
        (if (and (equal shell-state 22) (equal locked 1) (equal shell-fail 0)
                 (equal child 0) (equal clear 0)) 1 0)
        generated))

(defund fq684-uart-observation (service u)
  (b* (((list active failed append-ready step-ready valid &) service)
       ((list (list (list (list & & (list phase cmd pending & &))
                          (list busy & &)) token) clear & shift) u)
       (appendp (and (equal active 1) (equal phase 1) (equal cmd 0)))
       (stepp (and (equal active 1) (equal phase 1) (equal cmd 1)))
       (resultp (and (equal active 1) (equal phase 2) (equal valid 1))))
    (list (if appendp append-ready 0) (if stepp step-ready 0) (if resultp 1 0)
          (if (equal active 1) clear 0)
          (if (and (equal phase 2) (equal pending 1)) 0 token)
          (if appendp 1 0) (if stepp 1 0)
          (if (equal busy 0) 1 (loghead 1 shift))
          (if (and resultp (equal failed 0)) 1 0))))

(defconst *fq684-uart-registers*
  '(("receiver.state_q" rx-phase rx-phase-c rx-phase-seen next-rx-phase)
    ("receiver.counter_q" rx-timer rx-timer-c rx-timer-seen next-rx-timer)
    ("receiver.bit_q" rx-bit rx-bit-c rx-bit-seen next-rx-bit)
    ("receiver.shift_q" rx-shift rx-shift-c rx-shift-seen next-rx-shift)
    ("receiver.byte_o" rx-byte rx-byte-c rx-byte-seen next-rx-byte)
    ("receiver.byte_valid_o" rx-valid rx-valid-c rx-valid-seen next-rx-valid)
    ("receiver.serial_meta_q" rx-meta rx-meta-c rx-meta-seen next-rx-meta)
    ("receiver.serial_sync_q" rx-sync rx-sync-c rx-sync-seen next-rx-sync)
    ("request_index_q" ri ri-c ri-seen next-ri)
    ("request_crc_q" rc rc-c rc-seen next-rc)
    ("request_opcode_q" op op-c op-seen next-op)
    ("request_token_low_q" lo lo-c lo-seen next-lo)
    ("request_token_high_q" hi hi-c hi-seen next-hi)
    ("state_q" phase phase-c phase-seen next-phase)
    ("command_q" command command-c command-seen next-command)
    ("clear_pending_q" pending pending-c pending-seen next-pending)
    ("recovery_clear_q" recovery recovery-c recovery-seen next-recovery)
    ("response_index_q" index index-c index-seen next-index)
    ("transmitter.busy_q" busy busy-c busy-seen next-busy)
    ("transmitter.bit_q" ordinal ordinal-c ordinal-seen next-ordinal)
    ("transmitter.counter_q" timer timer-c timer-seen next-timer)
    ("command_token_q" token token-c token-seen next-token)
    ("clear_command_q" clear clear-c clear-q next-clear)
    ("response_kind_q" kind kind-c kind-seen next-kind)
    ("response_token_q" payload payload-c payload-seen next-payload)
    ("response_crc_q" crc crc-c crc-seen next-crc)
    ("transmitter.shift_q" shift shift-c shift-seen next-shift)))

(defconst *fq684-uart-service*
  '(("machine_active" active active-c active-seen nil)
    ("aggregate_fail" failed failed-c failed-seen nil)
    ("u_token_shell.append_ready_o" append-ready append-ready-c append-ready-seen nil)
    ("u_token_shell.step_ready_o" step-ready step-ready-c step-ready-seen nil)
    ("u_token_shell.state_q" shell-state shell-state-c shell-state-seen nil)
    ("u_token_shell.model_lock_i" locked locked-c locked-seen nil)
    ("u_token_shell.fail_q" shell-fail shell-fail-c shell-fail-seen nil)
    ("u_token_shell.child_fault" child child-c child-seen nil)
    ("u_token_shell.generated_token_q" generated generated-c generated-seen nil)))

(defmacro fq684-uart-ports-event ()
  (let ((u "u_fixed_uart."))
    `(defsvtv$ fq684-uart-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" board-low) ("uart_rx_i" serial))
         :overrides ,(append (fq468-kv-hash-register-ports u *fq684-uart-registers* nil)
                             (fq468-kv-hash-register-ports "u_machine.u_machine." *fq684-uart-service* nil))
         :outputs (("u_machine.u_machine.u_token_shell.append_transfer" append-take)
                   ("u_machine.u_machine.u_token_shell.step_transfer" step-take)
                   ("u_machine.u_machine.u_token_shell.token_transfer" token-take)
                   ("u_machine.u_machine.u_token_shell.clear_i" clear-seen)
                   ("u_machine.u_machine.u_token_shell.append_token_i" append-token)
                   ("u_machine.u_machine.u_token_shell.append_valid_i" append-valid)
                   ("u_machine.u_machine.u_token_shell.step_valid_i" step-valid)
                   ("uart_tx_o" pad)
                   ("u_fixed_uart.out_valid_i" result-valid)
                   ("u_fixed_uart.out_ready_o" result-ready)))
        (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" board-rise)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" board-after))
         :outputs ,(fq468-kv-hash-register-ports u *fq684-uart-registers* t))))))

(fq684-uart-ports-event)
(def-svtv-data-export fq684-uart-data)

(defmacro fq684-uart-reg-list (a)
  `(list (list (list (list (list ,@(take 8 a)) (list ,@(take 5 (nthcdr 8 a)))
                           (list ,@(take 5 (nthcdr 13 a))))
                     (list ,@(take 3 (nthcdr 18 a)))) ,(nth 21 a))
         ,(nth 22 a) (list ,@(take 3 (nthcdr 23 a))) ,(nth 26 a)))

(defun fq684-uart-lasts (x)
  (if (endp x) nil (cons (nth 4 (car x)) (fq684-uart-lasts (cdr x)))))

(defmacro fq684-uart-edge-events ()
  (let* ((vars (strip-cadrs *fq684-uart-registers*))
         (pins (strip-cadrs *fq684-uart-service*))
         (after (fq684-uart-lasts *fq684-uart-registers*)))
    `(progn
       (make-event
        '(def-svtv-generalized-thm fq684-uart-reset-algebra
           :svtv fq684-uart-ports :svtv-spec fq684-uart-spec
           :input-vars (board-after) :spec-override-vars () :override-vars ()
           :input-var-bindings ((board-low 0) (board-rise 0))
           :unsigned-byte-hyps t :output-vars ,after
           :concl (equal (fq684-uart-reg-list ,after) *fq684-uart-initial*)
           :rule-classes nil))
       (make-event
        '(def-svtv-to-fsm-thm fq684-uart-g50-reset
           :svtv-spec-thmname fq684-uart-reset-algebra :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm fq684-uart-live-algebra
           :svtv fq684-uart-ports :svtv-spec fq684-uart-spec
           :input-vars (serial) :spec-override-vars () :override-vars ,(append vars pins)
           :input-var-bindings ((board-low 1) (board-rise 1) (board-after 1))
           :unsigned-byte-hyps t
           :output-vars (,@after append-take step-take token-take clear-seen append-token
                                 append-valid step-valid pad result-valid result-ready)
           :hyp (fq684-uart-state-p (fq684-uart-reg-list ,vars))
           :concl (let ((current (fq684-uart-reg-list ,vars))
                        (after (fq684-uart-reg-list ,after))
                        (service (fq684-uart-service ,@pins clear)))
                    (and (equal after (fq684-uart-next serial service current))
                         (fq684-uart-state-p after)
                         (equal (list append-take step-take token-take clear-seen append-token
                                      append-valid step-valid pad
                                      (if (equal result-ready 1) result-valid 0))
                                (fq684-uart-observation service current))))
           :lemma-args (:rule-classes nil) :rule-classes nil))
       (make-event
        '(def-svtv-to-fsm-thm fq684-uart-g50-live
           :svtv-spec-thmname fq684-uart-live-algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrites
         fq684-uart-state-p fq684-uart-crc fq684-uart-byte fq684-uart-response fq684-uart-shift
         fq684-uart-clear fq684-uart-next fq684-uart-observation fq684-uart-service
         fq565-uart-with-command-token-defined-p fq565-uart-with-serializer-defined-p
         fq565-uart-pin-and-control-defined-p fq565-uart-receiver-and-request-defined-p
         fq565-uart-bridge-control-defined-p fq565-uart-transmit-control-defined-p
         fq468-uart-rx-defined-state fq565-uart-machine-service-from-shell
         fq565-uart-with-command-token-step fq565-uart-command-token-model-step
         fq565-uart-shell-to-machine-service fq565-uart-with-shell-step
         fq565-uart-with-serializer-step fq565-uart-transmit-control-step
         fq565-uart-pin-and-control-step fq565-uart-service-with-derived-tx-ready
         fq565-uart-command-token-step fq565-uart-request-prefix-advance
         fq565-uart-bridge-control-step fq565-uart-request-refusal-code
         fq565-uart-waiting-clear-request-p fq468-uart-rx-advance fq468-uart-rx-step
         fq468-uart-request-prefix-step fq468-uart-crc-byte fq468-uart-crc-bits))
 (make-event
  '(def-svtv-refinement fq684-uart-ports fq684-uart-data
     :svtv-spec fq684-uart-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq684-uart-edge-events))
