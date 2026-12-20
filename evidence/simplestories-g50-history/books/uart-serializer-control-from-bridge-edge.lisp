(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defund fq565-uart-transmit-control-step (phase busy ordinal timer)
  (cond ((equal busy 0)
         (if (equal phase 3) '(1 0 216) (list busy ordinal timer)))
        ((not (equal timer 0))
         (list 1 ordinal (loghead 8 (- timer 1))))
        ((equal ordinal 9)
         (list 0 ordinal timer))
        (t (list 1 (loghead 4 (+ 1 ordinal)) 216))))

(defsvtv$ fq565-uart-transmit-control-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low))
    :overrides (("u_fixed_uart.state_q" phase :cond phase-c :output phase-seen)
                ("u_fixed_uart.transmitter.busy_q" busy :cond busy-c :output busy-seen)
                ("u_fixed_uart.transmitter.bit_q" ordinal :cond ordinal-c :output ordinal-seen)
                ("u_fixed_uart.transmitter.counter_q" timer :cond timer-c :output timer-seen))
    :outputs (("u_fixed_uart.tx_ready" ready)))
   (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
   (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
    :outputs (("u_fixed_uart.transmitter.busy_q" next-busy)
              ("u_fixed_uart.transmitter.bit_q" next-ordinal)
              ("u_fixed_uart.transmitter.counter_q" next-timer)))))

(def-svtv-data-export fq565-uart-transmit-control-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-uart-transmit-control-ports fq565-uart-transmit-control-data
     :svtv-spec fq565-uart-transmit-control-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-transmit-control-algebra
     :svtv fq565-uart-transmit-control-ports :svtv-spec fq565-uart-transmit-control-spec
     :input-vars () :spec-override-vars () :override-vars (phase busy ordinal timer)
     :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :unsigned-byte-hyps t :output-vars (ready next-busy next-ordinal next-timer)
     :enable (fq565-uart-transmit-control-step)
     :concl (and (equal ready (if (equal busy 0) 1 0))
                 (equal (list next-busy next-ordinal next-timer)
                        (fq565-uart-transmit-control-step phase busy ordinal timer)))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-uart-serializer-readiness-and-motion-follow-bridge-control
     :svtv-spec-thmname fq565-uart-transmit-control-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-transmit-control-reset-algebra
     :svtv fq565-uart-transmit-control-ports :svtv-spec fq565-uart-transmit-control-spec
     :input-vars (rst-after) :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0))
     :unsigned-byte-hyps t :output-vars (next-busy next-ordinal next-timer)
     :concl (equal (list next-busy next-ordinal next-timer) '(0 0 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-uart-serializer-starts-idle-with-reset-released-after-the-rise
     :svtv-spec-thmname fq565-uart-transmit-control-reset-algebra
     :eliminate-override-vars :all :rule-classes nil)))
