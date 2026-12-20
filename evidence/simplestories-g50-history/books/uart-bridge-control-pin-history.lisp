(in-package "SV")

(include-book "uart-bridge-control-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-refusal-from-pin-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Sample the registered byte and parser prefix from before the edge.
(defund fq565-uart-pin-and-control-step (serial service snapshot)
  (b* (((list receiver request control) snapshot)
       ((list command-ready result-valid tx-ready) service))
    (list (fq468-uart-rx-advance serial receiver)
          (fq565-uart-request-prefix-advance
           (list (first control) (third control) result-valid) receiver request)
          (fq565-uart-bridge-control-step
           control command-ready result-valid tx-ready (nth 5 receiver) (nth 4 receiver)
           (first request) (second request) (third request) (fourth request) (fifth request)))))

(defun fq565-uart-run-pin-and-control (samples services snapshot)
  (if (endp samples)
      snapshot
    (fq565-uart-run-pin-and-control (cdr samples) (cdr services)
                                   (fq565-uart-pin-and-control-step (car samples) (car services) snapshot))))

(defund fq565-uart-bridge-control-pin (name k outs)
  (fq468-projection-tile-pin name (fq565-uart-bridge-control-ports-fsm-output-map) k outs))

(defund fq565-uart-bridge-control-at (k outs)
  (list (fq565-uart-bridge-control-pin 'phase-seen k outs)
        (fq565-uart-bridge-control-pin 'command-seen k outs)
        (fq565-uart-bridge-control-pin 'pending-seen k outs)
        (fq565-uart-bridge-control-pin 'recovery-seen k outs)
        (fq565-uart-bridge-control-pin 'response-index-seen k outs)))

(defund fq565-uart-control-service-at (k outs)
  (list (fq565-uart-bridge-control-pin 'command-ready-seen k outs)
        (fq565-uart-bridge-control-pin 'result-valid-seen k outs)
        (fq565-uart-bridge-control-pin 'tx-ready-seen k outs)))

(defund fq565-uart-pin-and-control-at (k outs)
  (append (fq565-uart-receiver-and-request-at k outs)
          (list (fq565-uart-bridge-control-at k outs))))

(defund fq565-uart-bridge-control-defined-p (control)
  (b* (((list phase command pending recovery response-index) control))
    (and (unsigned-byte-p 3 phase) (unsigned-byte-p 2 command)
         (unsigned-byte-p 1 pending) (unsigned-byte-p 1 recovery)
         (unsigned-byte-p 3 response-index))))

(defund fq565-uart-pin-and-control-defined-p (snapshot)
  (and (fq565-uart-receiver-and-request-defined-p (list (first snapshot) (second snapshot)))
       (fq565-uart-bridge-control-defined-p (third snapshot))))

(defund fq565-uart-control-clock (k envs outs)
  (b* (((list command-ready result-valid tx-ready) (fq565-uart-control-service-at k outs)))
    (and (fq565-uart-parser-pad-clock k envs outs)
         (fq468-clock (fq565-uart-bridge-control-ports-fsm-constraints) k envs outs)
         (fq468-clock (fq565-uart-refusal-ports-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 command-ready)
         (unsigned-byte-p 1 result-valid)
         (unsigned-byte-p 1 tx-ready))))

(defun fq565-uart-control-window (n k envs outs)
  (if (zp n)
      t
    (and (fq565-uart-control-clock k envs outs)
         (fq565-uart-control-window (1- n) (+ 2 k) envs outs))))

(defun fq565-uart-control-service-window (n k outs)
  (if (zp n)
      nil
    (cons (fq565-uart-control-service-at k outs)
          (fq565-uart-control-service-window (1- n) (+ 2 k) outs))))

(local
 (defthm fq565-legal-request-opcode-fits-in-the-bridge-latch
   (implies (and (unsigned-byte-p 8 opcode)
                 (not (fq565-uart-request-refusal-code byte crc opcode low high 0)))
            (unsigned-byte-p 2 opcode))
   :hints (("Goal" :in-theory (enable fq565-uart-request-refusal-code unsigned-byte-p)))))

(local
 (defthm fq565-uart-bridge-control-step-keeps-field-widths
   (implies (and (fq565-uart-bridge-control-defined-p control)
                 (unsigned-byte-p 8 opcode))
            (fq565-uart-bridge-control-defined-p
             (fq565-uart-bridge-control-step
              control command-ready result-valid tx-ready rx-valid byte index crc opcode low high)))
   :hints (("Goal"
            :in-theory (enable fq565-uart-bridge-control-step fq565-uart-bridge-control-defined-p)))))

(local
 (defthm fq565-uart-control-probes-match-the-decoder-and-receiver
   (b* (((list receiver (list index crc opcode low high)) (fq565-uart-receiver-and-request-at k outs))
        ((list phase pending result) (fq565-uart-receive-mode-at k outs)))
     (and (equal (fq565-uart-bridge-control-pin 'phase-seen k outs) phase)
          (equal (fq565-uart-bridge-control-pin 'pending-seen k outs) pending)
          (equal (fq565-uart-bridge-control-pin 'result-valid-seen k outs) result)
          (equal (fq565-uart-bridge-control-pin 'rx-valid-seen k outs) (nth 5 receiver))
          (equal (fq565-uart-bridge-control-pin 'byte-seen k outs) (nth 4 receiver))
          (equal (fq565-uart-bridge-control-pin 'index-seen k outs) index)
          (equal (fq565-uart-bridge-control-pin 'crc-seen k outs) crc)
          (equal (fq565-uart-bridge-control-pin 'opcode-seen k outs) opcode)
          (equal (fq565-uart-bridge-control-pin 'low-seen k outs) low)
          (equal (fq565-uart-bridge-control-pin 'high-seen k outs) high)
          (equal (fq565-uart-refusal-pin 'received-seen k outs) (nth 4 receiver))
          (equal (fq565-uart-refusal-pin 'expected-seen k outs) crc)
          (equal (fq565-uart-refusal-pin 'opcode-seen k outs) opcode)
          (equal (fq565-uart-refusal-pin 'low-seen k outs) low)
          (equal (fq565-uart-refusal-pin 'high-seen k outs) high)
          (equal (fq565-uart-refusal-pin 'unknown-seen k outs)
                 (fq565-uart-bridge-control-pin 'unknown-seen k outs))))
   :hints (("Goal"
            :use fq468-g50-uart-parser-observes-the-physical-receivers-byte-and-valid-wires
            :in-theory (e/d (fq565-uart-bridge-control-pin fq565-uart-refusal-pin
                             fq565-uart-receiver-and-request-at fq565-uart-receive-mode-at
                             fq468-uart-request-prefix-at fq468-uart-request-prefix-pin fq468-projection-tile-pin
                             (:e fq565-uart-bridge-control-ports-fsm-output-map)
                             (:e fq468-uart-request-prefix-ports-fsm-output-map)
                             (:e fq565-uart-refusal-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons fq468-uart-rx-state-at))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-live-control-match
   (b* ((outs (fq468-outputs envs initst))
        ((list receiver request control) (fq565-uart-pin-and-control-at k outs))
        ((list command-ready result-valid tx-ready) (fq565-uart-control-service-at k outs))
        (end (fq565-uart-bridge-control-at (+ 2 k) outs)))
     (implies (and (fq565-uart-control-clock k envs outs)
                   (fq565-uart-pin-and-control-defined-p (fq565-uart-pin-and-control-at k outs)))
              (equal end (fq565-uart-bridge-control-step
                          control command-ready result-valid tx-ready (nth 5 receiver) (nth 4 receiver)
                          (first request) (second request) (third request) (fourth request) (fifth request)))))
   :hints (("Goal"
            :use ((:instance fq565-uart-control-probes-match-the-decoder-and-receiver
                    (outs (fq468-outputs envs initst)))
                  (:instance fq565-g50-known-decoded-request-fields-deassert-the-unknown-guard
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq565-g50-uart-bridge-control-follows-receive-and-service-samples
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq565-uart-control-clock fq565-uart-pin-and-control-defined-p
                             fq565-uart-pin-and-control-at fq565-uart-receiver-and-request-at
                             fq565-uart-receiver-and-request-defined-p fq468-uart-rx-defined-state
                             fq565-uart-parser-pad-clock fq468-uart-request-prefix-sampled-clock
                             fq565-uart-control-service-at fq565-uart-bridge-control-defined-p fq565-uart-bridge-control-at
                             fq565-uart-bridge-control-pin fq565-uart-refusal-pin fq468-projection-tile-pin
                             fq468-clock fq468-outputs
                             (:e fq565-uart-bridge-control-ports-fsm-output-map)
                             (:e fq565-uart-refusal-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p fq468-uart-rx-state-at
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-live-control-widths
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq565-uart-control-clock k envs outs)
                   (fq565-uart-pin-and-control-defined-p (fq565-uart-pin-and-control-at k outs)))
              (fq565-uart-bridge-control-defined-p (fq565-uart-bridge-control-at (+ 2 k) outs))))
   :hints (("Goal"
            :use (fq565-uart-live-control-match
                  (:instance fq565-uart-bridge-control-step-keeps-field-widths
                    (control (third (fq565-uart-pin-and-control-at k (fq468-outputs envs initst))))
                    (command-ready (first (fq565-uart-control-service-at k (fq468-outputs envs initst))))
                    (result-valid (second (fq565-uart-control-service-at k (fq468-outputs envs initst))))
                    (tx-ready (third (fq565-uart-control-service-at k (fq468-outputs envs initst))))
                    (rx-valid (nth 5 (first (fq565-uart-pin-and-control-at k (fq468-outputs envs initst)))))
                    (byte (nth 4 (first (fq565-uart-pin-and-control-at k (fq468-outputs envs initst)))))
                    (index (first (second (fq565-uart-pin-and-control-at k (fq468-outputs envs initst)))))
                    (crc (second (second (fq565-uart-pin-and-control-at k (fq468-outputs envs initst)))))
                    (opcode (third (second (fq565-uart-pin-and-control-at k (fq468-outputs envs initst)))))
                    (low (fourth (second (fq565-uart-pin-and-control-at k (fq468-outputs envs initst)))))
                    (high (fifth (second (fq565-uart-pin-and-control-at k (fq468-outputs envs initst)))))))
            :in-theory (e/d (fq565-uart-pin-and-control-defined-p fq565-uart-receiver-and-request-defined-p)
                            ((tau-system) fq468-outputs fq565-uart-bridge-control-at fq565-uart-bridge-control-defined-p
                             fq565-uart-pin-and-control-at fq565-uart-control-service-at
                             fq565-uart-control-clock fq565-uart-bridge-control-step
                             fq565-uart-bridge-control-step-keeps-field-widths))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-a-defined-uart-clock-follows-the-joint-pin-and-control-model
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-pin-and-control-at k outs))
       (end (fq565-uart-pin-and-control-at (+ 2 k) outs)))
    (implies (and (natp k) (fq565-uart-control-clock k envs outs)
                  (fq565-uart-pin-and-control-defined-p snapshot))
             (and (fq565-uart-pin-and-control-defined-p end)
                  (equal end (fq565-uart-pin-and-control-step (fq468-uart-rx-pad-input k envs)
                                                             (fq565-uart-control-service-at k outs)
                                                             snapshot)))))
  :hints (("Goal"
           :use (fq565-uart-live-control-match fq565-uart-live-control-widths
                 (:instance fq565-g50-uart-request-history-follows-arbitrary-sampled-pad-bits (n 1))
                 (:instance fq565-uart-control-probes-match-the-decoder-and-receiver
                   (outs (fq468-outputs envs initst))))
           :expand ((fq565-uart-parser-pad-window 1 k envs (fq468-outputs envs initst))
                    (fq565-uart-parser-pad-window 0 (+ 2 k) envs (fq468-outputs envs initst))
                    (fq565-uart-receive-mode-window 1 k (fq468-outputs envs initst))
                    (fq565-uart-receive-mode-window 0 (+ 2 k) (fq468-outputs envs initst))
                    (fq468-uart-rx-input-window 1 k envs)
                    (fq468-uart-rx-input-window 0 (+ 2 k) envs))
           :in-theory (e/d (fq565-uart-control-clock fq565-uart-pin-and-control-at
                            fq565-uart-pin-and-control-step fq565-uart-pin-and-control-defined-p
                            fq565-uart-receiver-and-request-at fq565-uart-receive-mode-at
                            fq565-uart-bridge-control-at fq565-uart-control-service-at
                            fq468-uart-rx-input-window fq565-uart-parser-pad-window fq565-uart-receive-mode-window)
                           ((tau-system) fq468-outputs fq468-uart-rx-pad-input fq468-uart-rx-advance
                            fq565-uart-bridge-control-defined-p fq565-uart-request-prefix-advance
                            fq468-uart-rx-state-at fq468-uart-request-prefix-at fq468-uart-request-prefix-pin
                            fq565-uart-receiver-and-request-defined-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq565-g50-uart-bridge-control-follows-arbitrary-sampled-pin-histories
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-pin-and-control-at k outs)))
    (implies (and (natp n) (natp k) (fq565-uart-control-window n k envs outs)
                  (fq565-uart-pin-and-control-defined-p snapshot))
             (let ((end (fq565-uart-pin-and-control-at (+ k (* 2 n)) outs)))
               (and (fq565-uart-pin-and-control-defined-p end)
                    (equal end (fq565-uart-run-pin-and-control
                                (fq468-uart-rx-input-window n k envs)
                                (fq565-uart-control-service-window n k outs) snapshot))))))
  :hints (("Goal"
           :induct (fq565-uart-control-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-uart-control-clock fq565-uart-pin-and-control-at
                               fq565-uart-pin-and-control-defined-p fq565-uart-pin-and-control-step
                               fq565-uart-control-service-at fq468-uart-rx-pad-input)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq565-g50-a-defined-uart-clock-follows-the-joint-pin-and-control-model
           :do-not-induct t))
  :rule-classes nil)
