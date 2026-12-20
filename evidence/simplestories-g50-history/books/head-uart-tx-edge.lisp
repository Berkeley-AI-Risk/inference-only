(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-uart-tx-edge ()
  (let ((p "u_fixed_uart.transmitter."))
    `(defsvtv$ fq468-uart-tx-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low))
         :overrides
         ((,(concatenate 'string p "busy_q") busy :cond busy-c :output busy-seen)
          (,(concatenate 'string p "bit_q") ordinal :cond ord-c :output ord-seen)
          (,(concatenate 'string p "counter_q") timer :cond timer-c :output timer-seen)
          (,(concatenate 'string p "shift_q") shift :cond shift-c :output shift-seen)
          (,(concatenate 'string p "byte_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "byte_i") byte :cond byte-c :output byte-seen))
         :outputs
         ((,(concatenate 'string p "byte_ready_o") ready)
          ("uart_tx_o" pad)))
        (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
         :outputs
         ((,(concatenate 'string p "busy_q") next-busy)
          (,(concatenate 'string p "bit_q") next-ordinal)
          (,(concatenate 'string p "counter_q") next-timer)
          (,(concatenate 'string p "shift_q") next-shift)))))))

(fq468-define-uart-tx-edge)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-uart-tx-data)
 (make-event
  '(def-svtv-refinement fq468-uart-tx-edge fq468-uart-tx-data
     :svtv-spec fq468-uart-tx-spec :inclusive-overridekeys t
     :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-uart-tx-launch-algebra
     :svtv fq468-uart-tx-edge :svtv-spec fq468-uart-tx-spec
     :input-vars () :spec-override-vars () :override-vars (byte)
     :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :override-var-bindings ((busy 0) (valid 1))
     :unsigned-byte-hyps t :output-vars (ready pad next-busy next-ordinal next-timer next-shift)
     :concl (and (equal ready 1) (equal pad 1) (equal next-busy 1)
                 (equal next-ordinal 0) (equal next-timer 216)
                 (equal next-shift (+ 512 (* 2 byte))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-uart-launches-one-217-clock-per-bit-character
     :svtv-spec-thmname fq468-uart-tx-launch-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-uart-tx-owned-bit-algebra
     :svtv fq468-uart-tx-edge :svtv-spec fq468-uart-tx-spec
     :input-vars () :spec-override-vars () :override-vars (ordinal timer shift)
     :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :override-var-bindings ((busy 1))
     :unsigned-byte-hyps t :output-vars (ready pad next-busy next-ordinal next-timer next-shift)
     :hyp (and (<= ordinal 9) (<= timer 216))
     :concl (let ((advance (and (equal timer 0) (< ordinal 9))))
              (and (equal ready 0) (equal pad (loghead 1 shift))
                   (equal next-busy (if (and (equal timer 0) (equal ordinal 9)) 0 1))
                   (equal next-ordinal (if advance (+ ordinal 1) ordinal))
                   (equal next-timer (if advance 216 (if (equal timer 0) 0 (- timer 1))))
                   (equal next-shift (if advance (+ 512 (logtail 1 shift)) shift))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-uart-transmitter-keeps-each-bit-for-217-clocks
     :svtv-spec-thmname fq468-uart-tx-owned-bit-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-uart-tx-reset-algebra
     :svtv fq468-uart-tx-edge :svtv-spec fq468-uart-tx-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0) (rst-after 0))
     :unsigned-byte-hyps t :output-vars (next-busy next-ordinal next-timer next-shift)
     :concl (and (equal next-busy 0) (equal next-ordinal 0)
                 (equal next-timer 0) (equal next-shift 1023))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-uart-reset-releases-the-serializer-to-idle
     :svtv-spec-thmname fq468-uart-tx-reset-algebra
     :eliminate-override-vars :all :rule-classes nil)))
