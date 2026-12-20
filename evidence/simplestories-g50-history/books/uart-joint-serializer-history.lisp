(in-package "SV")

(include-book "uart-step-transfer-pin-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-serializer-control-from-bridge-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *fq565-uart-initial-with-serializer*
  (list *fq565-uart-initial-pin-and-control* '(0 0 0)))

(defund fq565-uart-transmit-control-pin (name k outs)
  (fq468-projection-tile-pin name (fq565-uart-transmit-control-ports-fsm-output-map) k outs))

(defund fq565-uart-transmit-control-at (k outs)
  (list (fq565-uart-transmit-control-pin 'busy-seen k outs)
        (fq565-uart-transmit-control-pin 'ordinal-seen k outs)
        (fq565-uart-transmit-control-pin 'timer-seen k outs)))

(defund fq565-uart-with-serializer-at (k outs)
  (list (fq565-uart-pin-and-control-at k outs)
        (fq565-uart-transmit-control-at k outs)))

(defund fq565-uart-transmit-control-defined-p (tx)
  (and (unsigned-byte-p 1 (first tx))
       (unsigned-byte-p 4 (second tx))
       (unsigned-byte-p 8 (third tx))))

(defund fq565-uart-with-serializer-defined-p (snapshot)
  (and (fq565-uart-pin-and-control-defined-p (first snapshot))
       (fq565-uart-transmit-control-defined-p (second snapshot))))

(defund fq565-uart-machine-service-at (k outs)
  (list (fq565-uart-bridge-control-pin 'command-ready-seen k outs)
        (fq565-uart-bridge-control-pin 'result-valid-seen k outs)))

(defund fq565-uart-service-with-derived-tx-ready (service snapshot)
  (list (first service) (second service) (if (equal (first (second snapshot)) 0) 1 0)))

(defund fq565-uart-with-serializer-step (serial service snapshot)
  (b* (((list bridge tx) snapshot))
    (list (fq565-uart-pin-and-control-step
           serial (fq565-uart-service-with-derived-tx-ready service snapshot) bridge)
          (fq565-uart-transmit-control-step
           (first (third bridge)) (first tx) (second tx) (third tx)))))

(defun fq565-uart-run-with-serializer (samples services snapshot)
  (if (endp samples)
      snapshot
    (fq565-uart-run-with-serializer
     (cdr samples) (cdr services)
     (fq565-uart-with-serializer-step (car samples) (car services) snapshot))))

(defun fq565-uart-derive-service-with-serializer (samples services snapshot)
  (if (endp samples)
      nil
    (cons (fq565-uart-service-with-derived-tx-ready (car services) snapshot)
          (fq565-uart-derive-service-with-serializer
           (cdr samples) (cdr services)
           (fq565-uart-with-serializer-step (car samples) (car services) snapshot)))))

(defund fq565-uart-with-serializer-clock (k envs outs)
  (b* (((list command-ready result-valid) (fq565-uart-machine-service-at k outs)))
    (and (fq468-uart-rx-samples-with-reset 1 k envs outs)
         (fq468-uart-request-prefix-sampled-clock 1 k envs outs)
         (unsigned-byte-p 1 (fq468-uart-rx-pad-input k envs))
         (fq468-clock (fq565-uart-transmit-control-ports-fsm-constraints) k envs outs)
         (fq468-clock (fq565-uart-bridge-control-ports-fsm-constraints) k envs outs)
         (fq468-clock (fq565-uart-refusal-ports-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 command-ready)
         (unsigned-byte-p 1 result-valid))))

(defun fq565-uart-with-serializer-window (n k envs outs)
  (if (zp n)
      t
    (and (fq565-uart-with-serializer-clock k envs outs)
         (fq565-uart-with-serializer-window (1- n) (+ 2 k) envs outs))))

(defun fq565-uart-machine-service-window (n k outs)
  (if (zp n)
      nil
    (cons (fq565-uart-machine-service-at k outs)
          (fq565-uart-machine-service-window (1- n) (+ 2 k) outs))))

(local
 (defthm fq565-uart-serializer-and-parser-probes-share-the-bridge-wires
   (b* (((list phase pending result) (fq565-uart-receive-mode-at k outs))
        (control (fq565-uart-bridge-control-at k outs))
        (service (fq565-uart-control-service-at k outs)))
     (and (equal phase (first control))
          (equal pending (third control))
          (equal result (second service))
          (equal (fq565-uart-transmit-control-pin 'phase-seen k outs) phase)
          (equal (fq565-uart-transmit-control-pin 'ready k outs) (third service))))
   :hints (("Goal"
            :in-theory (e/d (fq565-uart-receive-mode-at fq565-uart-bridge-control-at
                             fq468-uart-request-prefix-pin fq565-uart-bridge-control-pin
                             fq565-uart-control-service-at fq565-uart-transmit-control-pin
                             fq468-projection-tile-pin
                             (:e fq565-uart-transmit-control-ports-fsm-output-map)
                             (:e fq468-uart-request-prefix-ports-fsm-output-map)
                             (:e fq565-uart-bridge-control-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-live-transmitter-keeps-its-control-widths
   (implies (fq565-uart-transmit-control-defined-p tx)
            (fq565-uart-transmit-control-defined-p
             (fq565-uart-transmit-control-step phase (first tx) (second tx) (third tx))))
   :hints (("Goal"
            :in-theory (enable fq565-uart-transmit-control-defined-p fq565-uart-transmit-control-step)))))

(local
 (defthm fq565-uart-serializer-edge-and-ready-follow-the-joint-model
   (b* ((outs (fq468-outputs envs initst))
        (control (fq565-uart-bridge-control-at k outs))
        (tx (fq565-uart-transmit-control-at k outs)))
     (implies (and (fq565-uart-with-serializer-clock k envs outs)
                   (fq565-uart-bridge-control-defined-p control)
                   (fq565-uart-transmit-control-defined-p tx))
              (and (equal (fq565-uart-bridge-control-pin 'tx-ready-seen k outs)
                          (if (equal (first tx) 0) 1 0))
                   (equal (fq565-uart-transmit-control-at (+ 2 k) outs)
                          (fq565-uart-transmit-control-step
                           (first control) (first tx) (second tx) (third tx))))))
   :hints (("Goal"
            :use ((:instance fq565-g50-uart-serializer-readiness-and-motion-follow-bridge-control
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq565-uart-with-serializer-clock fq468-uart-request-prefix-sampled-clock
                             fq565-uart-bridge-control-at fq565-uart-bridge-control-defined-p
                             fq565-uart-transmit-control-defined-p fq565-uart-transmit-control-at
                             fq565-uart-transmit-control-pin fq565-uart-bridge-control-pin
                             fq468-clock fq468-outputs fq468-projection-tile-pin
                             (:e fq565-uart-transmit-control-ports-fsm-output-map)
                             (:e fq565-uart-bridge-control-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-derived-ready-qualifies-the-previous-control-clock
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-uart-with-serializer-at k outs)))
     (implies (and (fq565-uart-with-serializer-clock k envs outs)
                   (fq565-uart-with-serializer-defined-p snapshot))
              (and (fq565-uart-control-clock k envs outs)
                   (equal (fq565-uart-control-service-at k outs)
                          (fq565-uart-service-with-derived-tx-ready
                           (fq565-uart-machine-service-at k outs) snapshot)))))
   :hints (("Goal"
            :use (fq565-uart-serializer-edge-and-ready-follow-the-joint-model
                  (:instance fq565-uart-serializer-and-parser-probes-share-the-bridge-wires
                    (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq565-uart-with-serializer-clock fq565-uart-with-serializer-defined-p
                             fq565-uart-with-serializer-at fq565-uart-machine-service-at
                             fq565-uart-service-with-derived-tx-ready fq565-uart-control-clock
                             fq565-uart-control-service-at fq565-uart-parser-pad-clock fq565-uart-receive-mode-at
                             fq565-uart-pin-and-control-at fq565-uart-receiver-and-request-at
                             fq565-uart-pin-and-control-defined-p fq565-uart-bridge-control-defined-p
                             fq565-uart-bridge-control-at (:e unsigned-byte-p))
                            ((tau-system) fq468-outputs fq468-uart-rx-pad-input
                             fq565-uart-transmit-control-at fq468-uart-rx-state-at fq468-uart-request-prefix-at
                             (:d unsigned-byte-p)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-joint-uart-and-serializer-advance-without-a-transmit-ready-premise
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-with-serializer-at k outs))
       (end (fq565-uart-with-serializer-at (+ 2 k) outs))
       (service (fq565-uart-machine-service-at k outs)))
    (implies (and (natp k) (fq565-uart-with-serializer-clock k envs outs)
                  (fq565-uart-with-serializer-defined-p snapshot))
             (and (fq565-uart-control-clock k envs outs)
                  (equal (fq565-uart-control-service-at k outs)
                         (fq565-uart-service-with-derived-tx-ready service snapshot))
                  (fq565-uart-with-serializer-defined-p end)
                  (equal end (fq565-uart-with-serializer-step (fq468-uart-rx-pad-input k envs)
                                                              service snapshot)))))
  :hints (("Goal"
           :use (fq565-uart-derived-ready-qualifies-the-previous-control-clock
                 fq565-g50-a-defined-uart-clock-follows-the-joint-pin-and-control-model
                 fq565-uart-serializer-edge-and-ready-follow-the-joint-model
                 (:instance fq565-uart-live-transmitter-keeps-its-control-widths
                   (phase (first (fq565-uart-bridge-control-at k (fq468-outputs envs initst))))
                   (tx (fq565-uart-transmit-control-at k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq565-uart-with-serializer-at fq565-uart-with-serializer-defined-p
                            fq565-uart-with-serializer-step fq565-uart-pin-and-control-at
                            fq565-uart-receiver-and-request-at fq565-uart-pin-and-control-defined-p)
                           ((tau-system) fq468-outputs fq468-uart-rx-pad-input fq565-uart-with-serializer-clock
                            fq565-uart-control-clock fq565-uart-control-service-at fq565-uart-machine-service-at
                            fq565-uart-service-with-derived-tx-ready fq565-uart-pin-and-control-step
                            fq565-uart-transmit-control-step fq565-uart-transmit-control-at
                            fq565-uart-live-transmitter-keeps-its-control-widths))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq565-g50-uart-with-serializer-follows-the-rx-and-machine-service-history
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-with-serializer-at k outs))
       (samples (fq468-uart-rx-input-window n k envs))
       (services (fq565-uart-machine-service-window n k outs))
       (end (fq565-uart-with-serializer-at (+ k (* 2 n)) outs)))
    (implies (and (natp n) (natp k) (fq565-uart-with-serializer-window n k envs outs)
                  (fq565-uart-with-serializer-defined-p snapshot))
             (and (fq565-uart-control-window n k envs outs)
                  (equal (fq565-uart-control-service-window n k outs)
                         (fq565-uart-derive-service-with-serializer samples services snapshot))
                  (fq565-uart-with-serializer-defined-p end)
                  (equal end (fq565-uart-run-with-serializer samples services snapshot)))))
  :hints (("Goal"
           :induct (fq565-uart-with-serializer-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-uart-with-serializer-at
                               fq565-uart-with-serializer-defined-p fq565-uart-with-serializer-clock
                               fq565-uart-with-serializer-step fq565-uart-control-clock
                               fq565-uart-control-service-at fq565-uart-machine-service-at
                               fq565-uart-service-with-derived-tx-ready fq468-uart-rx-pad-input)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq565-g50-joint-uart-and-serializer-advance-without-a-transmit-ready-premise
           :do-not-induct t))
  :rule-classes nil)

(defund fq565-uart-with-serializer-reset-clock (k envs outs)
  (and (fq565-uart-pin-and-control-reset-clock k envs outs)
       (fq468-clock (fq565-uart-transmit-control-ports-fsm-constraints) k envs outs)))

(defthm fq565-g50-board-reset-initializes-the-full-uart-control-and-serializer
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-with-serializer-at (+ 2 k) outs)))
    (implies (fq565-uart-with-serializer-reset-clock k envs outs)
             (and (equal snapshot *fq565-uart-initial-with-serializer*)
                  (fq565-uart-with-serializer-defined-p snapshot))))
  :hints (("Goal"
           :use (fq565-g50-a-sampled-board-reset-establishes-the-joint-uart-model-state
                 (:instance fq565-g50-uart-serializer-starts-idle-with-reset-released-after-the-rise
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq565-uart-with-serializer-reset-clock fq565-uart-pin-and-control-reset-clock
                            fq565-uart-with-serializer-at fq565-uart-with-serializer-defined-p
                            fq565-uart-transmit-control-defined-p fq565-uart-transmit-control-at
                            fq565-uart-transmit-control-pin fq468-clock fq468-outputs fq468-projection-tile-pin
                            (:e fq565-uart-transmit-control-ports-fsm-output-map) (:e unsigned-byte-p))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take (:d unsigned-byte-p)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq565-uart-after-reset-is-a-natural-sample
   (implies (natp reset) (natp (+ 2 reset)))
   :rule-classes nil))

(defthm fq565-g50-from-reset-the-uart-derives-its-serializer-handshakes
  (b* ((outs (fq468-outputs envs initst))
       (start (+ 2 reset))
       (samples (fq468-uart-rx-input-window n start envs))
       (services (fq565-uart-machine-service-window n start outs))
       (end (fq565-uart-with-serializer-at (+ start (* 2 n)) outs)))
    (implies (and (natp n) (natp reset)
                  (fq565-uart-with-serializer-reset-clock reset envs outs)
                  (fq565-uart-with-serializer-window n start envs outs))
             (and (fq565-uart-control-window n start envs outs)
                  (equal (fq565-uart-control-service-window n start outs)
                         (fq565-uart-derive-service-with-serializer
                          samples services *fq565-uart-initial-with-serializer*))
                  (fq565-uart-with-serializer-defined-p end)
                  (equal end (fq565-uart-run-with-serializer
                              samples services *fq565-uart-initial-with-serializer*)))))
  :hints (("Goal"
           :use (fq565-uart-after-reset-is-a-natural-sample
                 (:instance fq565-g50-board-reset-initializes-the-full-uart-control-and-serializer (k reset))
                 (:instance fq565-g50-uart-with-serializer-follows-the-rx-and-machine-service-history
                   (k (+ 2 reset))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
