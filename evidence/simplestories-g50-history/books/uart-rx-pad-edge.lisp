(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defund fq468-uart-rx-step (phase timer ordinal shift byte meta sync serial)
  (let* ((start (and (equal phase 0) (equal sync 0)))
         (sample (and (not (equal phase 0)) (equal timer 0)))
         (data (and sample (equal phase 2)))
         (stop (and sample (equal phase 3)))
         (accept (and stop (equal sync 1))))
    (list (cond (start 1)
                ((and sample (equal phase 1)) (if (equal sync 0) 2 0))
                ((and data (equal ordinal 7)) 3)
                (stop 0)
                (t phase))
          (cond (start 107)
                ((and (not (equal phase 0)) (not sample)) (- timer 1))
                ((or (and sample (equal phase 1) (equal sync 0)) data) 216)
                (t timer))
          (cond ((and sample (equal phase 1) (equal sync 0)) 0)
                ((and data (< ordinal 7)) (+ 1 ordinal))
                (t ordinal))
          (if data
              (logapp ordinal shift (logapp 1 sync (logtail (+ 1 ordinal) shift)))
            shift)
          (if accept shift byte)
          (if accept 1 0)
          serial meta)))

(defsvtv$ fq468-uart-rx-pad-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low) ("uart_rx_i" serial))
   :overrides (("u_fixed_uart.receiver.state_q" phase :cond phase-c :output phase-seen)
               ("u_fixed_uart.receiver.counter_q" timer :cond timer-c :output timer-seen)
               ("u_fixed_uart.receiver.bit_q" ordinal :cond ord-c :output ordinal-seen)
               ("u_fixed_uart.receiver.shift_q" shift :cond shift-c :output shift-seen)
               ("u_fixed_uart.receiver.byte_o" byte :cond byte-c :output byte-seen)
               ("u_fixed_uart.receiver.serial_meta_q" meta :cond meta-c :output meta-seen)
               ("u_fixed_uart.receiver.serial_sync_q" sync :cond sync-c :output sync-seen)))
  (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
  (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
   :outputs (("u_fixed_uart.receiver.state_q" next-phase)
             ("u_fixed_uart.receiver.counter_q" next-timer)
             ("u_fixed_uart.receiver.bit_q" next-ordinal)
             ("u_fixed_uart.receiver.shift_q" next-shift)
             ("u_fixed_uart.rx_byte" next-byte)
             ("u_fixed_uart.rx_valid" next-valid)
             ("u_fixed_uart.receiver.serial_meta_q" next-meta)
             ("u_fixed_uart.receiver.serial_sync_q" next-sync)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-uart-rx-pad-data)
 (make-event
  '(def-svtv-refinement fq468-uart-rx-pad-ports fq468-uart-rx-pad-data
     :svtv-spec fq468-uart-rx-pad-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-rx-pad-clock-algebra
     :svtv fq468-uart-rx-pad-ports :svtv-spec fq468-uart-rx-pad-spec
     :input-vars (serial) :spec-override-vars ()
     :override-vars (phase timer ordinal shift byte meta sync)
     :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-timer next-ordinal next-shift next-byte next-valid next-meta next-sync)
     :enable (fq468-uart-rx-step)
     :concl (equal (list next-phase next-timer next-ordinal next-shift next-byte next-valid next-meta next-sync)
                   (fq468-uart-rx-step phase timer ordinal shift byte meta sync serial))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-uart-rx-samples-the-physical-pad-and-updates-the-bridge-byte
     :svtv-spec-thmname fq468-uart-rx-pad-clock-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-rx-pad-reset-algebra
     :svtv fq468-uart-rx-pad-ports :svtv-spec fq468-uart-rx-pad-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0) (rst-after 0))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-timer next-ordinal next-shift next-byte next-valid next-meta next-sync)
     :concl (equal (list next-phase next-timer next-ordinal next-shift next-byte next-valid next-meta next-sync)
                   '(0 0 0 0 0 0 1 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-reset-establishes-the-physical-uart-rx-idle-state
     :svtv-spec-thmname fq468-uart-rx-pad-reset-algebra
     :eliminate-override-vars :all :rule-classes nil)))
