(in-package "SV")
(include-book "source-declarations"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Follow the pad through the three source instances and use the exact
; parameterized UART's register and continuous-output equations.
(assert-event
 (and (member-equal (s14-instance-wire "chip" "uart_tx" "uart_tx" 1)
                    (module->aliaspairs (s14-mod-by-name "stories260k_board")))
      (member-equal (s14-instance-wire "service" "uart_tx" "uart_tx" 1)
                    (module->aliaspairs (s14-mod-by-name "stories260k_boundary")))
      (member-equal (s14-instance-wire "service" "rst_n" "service_rst_n" 1)
                    (module->aliaspairs (s14-mod-by-name "stories260k_boundary")))
      (member-equal (s14-instance-wire "tx" "serial_o" "uart_tx" 1)
                    (module->aliaspairs *s14-service*))
      (member-equal (s14-instance-wire "tx" "rst_n" "rst_n" 1)
                    (module->aliaspairs *s14-service*))
      (member-equal (s14-instance-wire "tx" "clk" "clk" 1)
                    (module->aliaspairs *s14-service*))))

(defconst *s260-tx-output-state* '(("busy_q" 1) ("shift_q" 10)))
(defconst *s260-tx-source-module* (s14-mod-by-name "fixed_uart_tx$CLKS_PER_BIT=234"))
(defconst *s260-tx-pad* (s14-module-driver "serial_o" 1 *s260-tx-source-module*))
(defconst *s260-tx-output-regs* (s14-module-equations *s260-tx-output-state*
                                                     *s260-tx-source-module*))

(defun s260-source-tx-during-reset (old-clk clk old-rst old-busy old-shift)
  (let* ((env (append (list (cons "clk" clk) (s14-old-pin "clk" old-clk)
                            (cons "rst_n" 0) (s14-old-pin "rst_n" old-rst))
                      (s14-field-env *s260-tx-output-state* (list old-busy old-shift))))
         (state (svexlist-eval *s260-tx-output-regs* env)))
    (svex-eval *s260-tx-pad* (pairlis$ '("busy_q" "shift_q") state))))

; Without either trigger, initially unassigned registers can still determine
; TX. X on this output is a one-bit 4vec, with upper=1 and lower=0.
(defthm stories260k-rtl-before-first-rise-with-static-reset
  (and (equal (s260-source-tx-during-reset 0 0 0 (4vec-x) (4vec-x))
              (4vec 1 0))
       (equal (s260-source-tx-during-reset 0 0 0 1 0) 0))
  :rule-classes nil)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm stories260k-rtl-reset-edge-establishes-idle-tx
  (and (equal (s260-source-tx-during-reset 0 1 0 old-busy old-shift) 1)
       (equal (s260-source-tx-during-reset 0 0 1 old-busy old-shift) 1))
  :rule-classes nil)
