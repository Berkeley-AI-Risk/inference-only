(in-package "SV")

(include-book "uart-rx-parser-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-uart-input-release-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low)))
   (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
   (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
    :outputs (("u_fixed_uart.receiver.state_q" rx-phase)
              ("u_fixed_uart.receiver.counter_q" rx-timer)
              ("u_fixed_uart.receiver.bit_q" rx-ordinal)
              ("u_fixed_uart.receiver.shift_q" rx-shift)
              ("u_fixed_uart.rx_byte" rx-byte)
              ("u_fixed_uart.rx_valid" rx-valid)
              ("u_fixed_uart.receiver.serial_meta_q" rx-meta)
              ("u_fixed_uart.receiver.serial_sync_q" rx-sync)
              ("u_fixed_uart.request_index_q" index)
              ("u_fixed_uart.request_crc_q" crc)
              ("u_fixed_uart.request_opcode_q" opcode)
              ("u_fixed_uart.request_token_low_q" token-low)
              ("u_fixed_uart.request_token_high_q" token-high)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-uart-input-release-data)
 (make-event
  '(def-svtv-refinement fq468-uart-input-release-ports fq468-uart-input-release-data
     :svtv-spec fq468-uart-input-release-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-input-release-algebra
     :svtv fq468-uart-input-release-ports :svtv-spec fq468-uart-input-release-spec
     :input-vars () :input-var-bindings ((rst-low 0) (rst-rise 0) (rst-after 1))
     :spec-override-vars () :override-vars () :unsigned-byte-hyps t
     :output-vars (rx-phase rx-timer rx-ordinal rx-shift rx-byte rx-valid rx-meta rx-sync
                   index crc opcode token-low token-high)
     :concl (and (equal (list rx-phase rx-timer rx-ordinal rx-shift rx-byte rx-valid rx-meta rx-sync)
                        '(0 0 0 0 0 0 1 1))
                 (equal (list index crc opcode token-low token-high) '(0 0 0 0 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-uart-input-registers-hold-their-reset-values-at-release
     :svtv-spec-thmname fq468-uart-input-release-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-uart-input-release-clock (k envs outs)
  (and (fq468-clock (fq468-uart-input-release-ports-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 0)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 0)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) 1)))

(defthm fq468-g50-the-receiver-and-parser-share-a-live-reset-release-boundary
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-uart-input-release-clock k envs outs)
             (and (equal (fq468-uart-rx-state-at (+ 2 k) outs) '(0 0 0 0 0 0 1 1))
                  (equal (fq468-uart-request-prefix-at (+ 2 k) outs) '(0 0 0 0 0)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-input-registers-hold-their-reset-values-at-release
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-uart-input-release-clock fq468-uart-rx-state-at fq468-uart-rx-pin
                            fq468-uart-request-prefix-at fq468-uart-request-prefix-pin
                            fq468-clock fq468-outputs fq468-projection-tile-pin
                            (:e fq468-uart-rx-pad-ports-fsm-output-map)
                            (:e fq468-uart-request-prefix-ports-fsm-output-map))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-the-empty-uart-prefix-survives-the-first-live-receiver-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-uart-input-release-clock k envs outs)
                  (fq468-uart-request-prefix-live-clock (+ 2 k) envs outs))
             (equal (fq468-uart-request-prefix-at (+ 2 (+ 2 k)) outs) '(0 0 0 0 0))))
  :hints (("Goal"
           :use (fq468-g50-the-receiver-and-parser-share-a-live-reset-release-boundary
                 (:instance fq468-g50-uart-parser-observes-the-physical-receivers-byte-and-valid-wires
                   (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-the-uart-request-prefix-survives-arbitrary-qualified-gaps-between-bytes
                   (n 1) (k (+ 2 k))))
           :in-theory (e/d (fq468-uart-request-gap-clocks fq468-uart-input-release-clock
                            fq468-clock (:e nth))
                           ((tau-system) fq468-outputs
                            fq468-uart-rx-state-at fq468-uart-request-prefix-at
                            fq468-uart-request-prefix-live-clock fq468-uart-request-prefix-pin))
           :do-not-induct t))
  :rule-classes nil)
