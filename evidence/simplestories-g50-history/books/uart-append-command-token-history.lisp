(in-package "SV")

(include-book "uart-append-token-from-request-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-machine-service-from-shell-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq565-uart-command-token-pin (name k outs)
  (fq468-projection-tile-pin name (fq565-uart-command-token-ports-fsm-output-map) k outs))

(defund fq565-uart-with-command-token-at (k outs)
  (list (fq565-uart-with-serializer-at k outs) (fq565-uart-command-token-pin 'token-seen k outs)))

(defund fq565-uart-with-command-token-defined-p (snapshot)
  (and (fq565-uart-with-serializer-defined-p (first snapshot))
       (unsigned-byte-p 12 (second snapshot))))

(defund fq565-uart-command-token-model-step (uart token)
  (b* (((list (list receiver request control) tx) uart))
    (fq565-uart-command-token-step
     (first control) token (third control) (if (equal (first tx) 0) 1 0)
     (nth 5 receiver) (nth 4 receiver) (first request) (second request)
     (third request) (fourth request) (fifth request))))

(defund fq565-uart-with-command-token-step (serial shell snapshot)
  (b* (((list uart token) snapshot))
    (list (fq565-uart-with-shell-step serial shell uart)
          (fq565-uart-command-token-model-step uart token))))

(defun fq565-uart-run-with-command-token (samples shell snapshot)
  (if (endp samples)
      snapshot
    (fq565-uart-run-with-command-token
     (cdr samples) (cdr shell) (fq565-uart-with-command-token-step (car samples) (car shell) snapshot))))

(defund fq565-uart-with-command-token-clock (k envs outs)
  (and (fq565-uart-with-shell-clock k envs outs)
       (fq468-clock (fq565-uart-command-token-ports-fsm-constraints) k envs outs)))

(defun fq565-uart-with-command-token-window (n k envs outs)
  (if (zp n)
      t
    (and (fq565-uart-with-command-token-clock k envs outs)
         (fq565-uart-with-command-token-window (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq565-uart-payload-probe-reads-the-physical-receiver
   (let ((receiver (fq468-uart-rx-state-at k outs)))
     (and (equal (fq565-uart-command-token-pin 'rx-valid-seen k outs) (nth 5 receiver))
          (equal (fq565-uart-command-token-pin 'byte-seen k outs) (nth 4 receiver))
          (equal (fq565-uart-refusal-pin 'received-seen k outs) (nth 4 receiver))))
   :hints (("Goal"
            :use fq468-g50-uart-parser-observes-the-physical-receivers-byte-and-valid-wires
            :in-theory (e/d (fq565-uart-command-token-pin fq565-uart-refusal-pin fq468-uart-request-prefix-pin
                             fq468-projection-tile-pin
                             (:e fq565-uart-command-token-ports-fsm-output-map)
                             (:e fq565-uart-refusal-ports-fsm-output-map)
                             (:e fq468-uart-request-prefix-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth fq468-uart-rx-state-at))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-defined-request-fields-discharge-the-native-payload-unknown-bit
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-uart-with-serializer-at k outs)))
     (implies (and (fq565-uart-with-shell-clock k envs outs)
                   (fq565-uart-with-serializer-defined-p snapshot))
              (equal (fq565-uart-command-token-pin 'unknown-seen k outs) 0)))
   :hints (("Goal"
            :use ((:instance fq565-g50-known-decoded-request-fields-deassert-the-unknown-guard
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq565-uart-payload-probe-reads-the-physical-receiver
                    (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq565-uart-with-shell-clock fq468-uart-request-prefix-sampled-clock
                             fq565-uart-with-serializer-at fq565-uart-with-serializer-defined-p
                             fq565-uart-pin-and-control-at fq565-uart-pin-and-control-defined-p
                             fq565-uart-receiver-and-request-at fq565-uart-receiver-and-request-defined-p
                             fq468-uart-rx-defined-state fq468-uart-request-prefix-at fq468-uart-request-prefix-pin
                             fq565-uart-command-token-pin fq565-uart-refusal-pin fq468-projection-tile-pin
                             fq468-clock fq468-outputs (:e unsigned-byte-p)
                             (:e fq565-uart-command-token-ports-fsm-output-map)
                             (:e fq565-uart-refusal-ports-fsm-output-map)
                             (:e fq468-uart-request-prefix-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take (:d unsigned-byte-p) fq468-uart-rx-state-at
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-modeled-transmitter-supplies-the-native-token-clock-ready-bit
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-uart-with-serializer-at k outs)))
     (implies (and (natp k) (fq565-uart-with-shell-clock k envs outs)
                   (fq565-uart-with-serializer-defined-p snapshot))
              (equal (fq565-uart-command-token-pin 'tx-ready-seen k outs)
                     (if (equal (first (second snapshot)) 0) 1 0))))
   :hints (("Goal"
            :use (fq565-g50-joint-uart-control-uses-the-native-guarded-shell-service-on-each-clock
                  fq565-g50-joint-uart-and-serializer-advance-without-a-transmit-ready-premise)
            :in-theory (e/d (fq565-uart-command-token-pin fq565-uart-control-service-at
                             fq565-uart-service-with-derived-tx-ready fq565-uart-bridge-control-pin
                             fq468-projection-tile-pin (:e fq565-uart-command-token-ports-fsm-output-map)
                             (:e fq565-uart-bridge-control-ports-fsm-output-map))
                            ((tau-system) fq468-outputs lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-native-command-token-follows-the-modeled-payload-step
   (b* ((outs (fq468-outputs envs initst))
        (uart (fq565-uart-with-serializer-at k outs))
        (token (fq565-uart-command-token-pin 'token-seen k outs)))
     (implies (and (natp k) (fq565-uart-with-command-token-clock k envs outs)
                   (fq565-uart-with-serializer-defined-p uart)
                   (unsigned-byte-p 12 token))
              (equal (fq565-uart-command-token-pin 'token-seen (+ 2 k) outs)
                     (fq565-uart-command-token-model-step uart token))))
   :hints (("Goal"
            :use (fq565-uart-defined-request-fields-discharge-the-native-payload-unknown-bit
                  fq565-uart-modeled-transmitter-supplies-the-native-token-clock-ready-bit
                  (:instance fq565-uart-payload-probe-reads-the-physical-receiver (outs (fq468-outputs envs initst)))
                  (:instance fq565-g50-the-uart-command-token-is-retained-or-decoded-from-the-request-fields
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq565-uart-with-command-token-clock fq565-uart-with-shell-clock fq468-uart-request-prefix-sampled-clock
                             fq565-uart-with-serializer-at fq565-uart-with-serializer-defined-p fq565-uart-pin-and-control-at
                             fq565-uart-pin-and-control-defined-p fq565-uart-receiver-and-request-at
                             fq565-uart-receiver-and-request-defined-p fq468-uart-rx-defined-state
                             fq468-uart-request-prefix-at fq468-uart-request-prefix-pin fq565-uart-bridge-control-at
                             fq565-uart-bridge-control-defined-p fq565-uart-bridge-control-pin
                             fq565-uart-command-token-model-step fq565-uart-command-token-pin
                             fq468-projection-tile-pin fq468-clock fq468-outputs (:e unsigned-byte-p)
                             (:e fq565-uart-command-token-ports-fsm-output-map)
                             (:e fq468-uart-request-prefix-ports-fsm-output-map)
                             (:e fq565-uart-bridge-control-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take (:d unsigned-byte-p) fq468-uart-rx-state-at
                             fq565-uart-transmit-control-at fq565-uart-command-token-step
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-command-token-model-preserves-the-payload-width
   (implies (and (fq565-uart-with-serializer-defined-p uart)
                 (unsigned-byte-p 12 token))
            (unsigned-byte-p 12 (fq565-uart-command-token-model-step uart token)))
   :hints (("Goal"
            :in-theory (e/d (fq565-uart-command-token-model-step fq565-uart-command-token-step)
                            (loghead logapp))))
   :rule-classes nil))

(defthm fq565-g50-the-full-uart-model-advances-the-payload-and-control-on-a-native-clock
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-with-command-token-at k outs))
       (end (fq565-uart-with-command-token-at (+ 2 k) outs)))
    (implies (and (natp k) (fq565-uart-with-command-token-clock k envs outs)
                  (fq565-uart-with-command-token-defined-p snapshot))
             (and (fq565-uart-with-command-token-defined-p end)
                  (equal end (fq565-uart-with-command-token-step
                              (fq468-uart-rx-pad-input k envs) (fq565-uart-shell-service-at k outs) snapshot)))))
  :hints (("Goal"
           :use (fq565-g50-joint-uart-control-uses-the-native-guarded-shell-service-on-each-clock
                 fq565-uart-native-command-token-follows-the-modeled-payload-step
                 (:instance fq565-uart-command-token-model-preserves-the-payload-width
                   (uart (fq565-uart-with-serializer-at k (fq468-outputs envs initst)))
                   (token (fq565-uart-command-token-pin 'token-seen k (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq565-uart-with-command-token-at fq565-uart-with-command-token-defined-p
                                        fq565-uart-with-command-token-step fq565-uart-with-command-token-clock
                                        acl2::car-cons acl2::cdr-cons))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq565-g50-uart-command-payload-follows-an-arbitrary-qualified-rx-history
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-with-command-token-at k outs))
       (end (fq565-uart-with-command-token-at (+ k (* 2 n)) outs)))
    (implies (and (natp n) (natp k) (fq565-uart-with-command-token-window n k envs outs)
                  (fq565-uart-with-command-token-defined-p snapshot))
             (and (fq565-uart-with-command-token-defined-p end)
                  (equal end (fq565-uart-run-with-command-token
                              (fq468-uart-rx-input-window n k envs)
                              (fq565-uart-shell-service-window n k outs) snapshot)))))
  :hints (("Goal"
           :induct (fq565-uart-with-command-token-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-uart-with-command-token-clock
                               fq565-uart-with-command-token-at fq565-uart-with-command-token-defined-p
                               fq565-uart-with-command-token-step fq468-uart-rx-pad-input fq565-uart-shell-service-at)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq565-g50-the-full-uart-model-advances-the-payload-and-control-on-a-native-clock
           :do-not-induct t))
  :rule-classes nil)

(defund fq565-uart-with-command-token-reset-clock (k envs outs)
  (and (fq565-uart-with-serializer-reset-clock k envs outs)
       (fq468-clock (fq565-uart-command-token-ports-fsm-constraints) k envs outs)))

(local
 (defthm fq565-g50-a-sampled-board-reset-establishes-the-command-token-model-state
   (let* ((outs (fq468-outputs envs initst))
          (snapshot (fq565-uart-with-command-token-at (+ 2 k) outs)))
     (implies (fq565-uart-with-command-token-reset-clock k envs outs)
              (and (equal snapshot (list *fq565-uart-initial-with-serializer* 0))
                   (fq565-uart-with-command-token-defined-p snapshot))))
   :hints (("Goal"
            :use (fq565-g50-board-reset-initializes-the-full-uart-control-and-serializer
                  (:instance fq565-g50-reset-initializes-the-uart-command-token-at-release
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq565-uart-with-command-token-reset-clock fq565-uart-with-serializer-reset-clock
                             fq565-uart-pin-and-control-reset-clock fq565-uart-with-command-token-at
                             fq565-uart-with-command-token-defined-p fq565-uart-command-token-pin
                             fq468-clock fq468-outputs fq468-projection-tile-pin
                             (:e fq565-uart-command-token-ports-fsm-output-map) (:e unsigned-byte-p))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take (:d unsigned-byte-p) lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-first-command-token-clock-is-natural
   (implies (natp reset) (natp (+ 2 reset)))
   :rule-classes nil))

(defthm fq565-g50-the-uart-command-token-follows-the-reset-rooted-rx-and-shell-history
  (b* ((outs (fq468-outputs envs initst))
       (start (+ 2 reset))
       (end (fq565-uart-with-command-token-at (+ start (* 2 n)) outs)))
    (implies (and (natp n) (natp reset)
                  (fq565-uart-with-command-token-reset-clock reset envs outs)
                  (fq565-uart-with-command-token-window n start envs outs))
             (and (fq565-uart-with-command-token-defined-p end)
                  (equal end (fq565-uart-run-with-command-token
                              (fq468-uart-rx-input-window n start envs)
                              (fq565-uart-shell-service-window n start outs)
                              (list *fq565-uart-initial-with-serializer* 0))))))
  :hints (("Goal"
           :use (fq565-uart-first-command-token-clock-is-natural
                 (:instance fq565-g50-a-sampled-board-reset-establishes-the-command-token-model-state (k reset))
                 (:instance fq565-g50-uart-command-payload-follows-an-arbitrary-qualified-rx-history (k (+ 2 reset))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
