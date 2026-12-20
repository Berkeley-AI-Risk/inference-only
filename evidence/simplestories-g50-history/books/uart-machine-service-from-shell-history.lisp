(in-package "SV")

(include-book "uart-joint-serializer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-machine-service-from-shell-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq565-uart-shell-service-pin (name k outs)
  (fq468-projection-tile-pin name (fq565-uart-shell-service-ports-fsm-output-map) k outs))

(defund fq565-uart-shell-service-at (k outs)
  (list (fq565-uart-shell-service-pin 'active-seen k outs)
        (fq565-uart-shell-service-pin 'failed-seen k outs)
        (fq565-uart-shell-service-pin 'append-ready-seen k outs)
        (fq565-uart-shell-service-pin 'step-ready-seen k outs)
        (fq565-uart-shell-service-pin 'result-seen k outs)))

(defund fq565-uart-shell-service-defined-p (shell)
  (b* (((list active failed append-ready step-ready result) shell))
    (and (unsigned-byte-p 1 active) (unsigned-byte-p 1 failed)
         (unsigned-byte-p 1 append-ready) (unsigned-byte-p 1 step-ready)
         (unsigned-byte-p 1 result))))

(defund fq565-uart-shell-to-machine-service (shell snapshot)
  (b* (((list active failed append-ready step-ready result) shell)
       (bridge (third (first snapshot))))
    (fq565-uart-machine-service-from-shell (first bridge) (second bridge) (third bridge)
                                          active failed append-ready step-ready result)))

(defund fq565-uart-with-shell-step (serial shell snapshot)
  (fq565-uart-with-serializer-step serial (fq565-uart-shell-to-machine-service shell snapshot) snapshot))

(defun fq565-uart-run-with-shell (samples shell snapshot)
  (if (endp samples)
      snapshot
    (fq565-uart-run-with-shell
     (cdr samples) (cdr shell) (fq565-uart-with-shell-step (car samples) (car shell) snapshot))))

(defun fq565-uart-derive-machine-services (samples shell snapshot)
  (if (endp samples)
      nil
    (cons (fq565-uart-shell-to-machine-service (car shell) snapshot)
          (fq565-uart-derive-machine-services
           (cdr samples) (cdr shell) (fq565-uart-with-shell-step (car samples) (car shell) snapshot)))))

(defund fq565-uart-with-shell-clock (k envs outs)
  (and (fq468-uart-rx-samples-with-reset 1 k envs outs)
       (fq468-uart-request-prefix-sampled-clock 1 k envs outs)
       (unsigned-byte-p 1 (fq468-uart-rx-pad-input k envs))
       (fq468-clock (fq565-uart-transmit-control-ports-fsm-constraints) k envs outs)
       (fq468-clock (fq565-uart-bridge-control-ports-fsm-constraints) k envs outs)
       (fq468-clock (fq565-uart-refusal-ports-fsm-constraints) k envs outs)
       (lhprobe-constraintlist-overridemux-eval
        (fq565-uart-shell-service-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
       (fq565-uart-shell-service-defined-p (fq565-uart-shell-service-at k outs))))

(defun fq565-uart-with-shell-window (n k envs outs)
  (if (zp n)
      t
    (and (fq565-uart-with-shell-clock k envs outs)
         (fq565-uart-with-shell-window (1- n) (+ 2 k) envs outs))))

(defun fq565-uart-shell-service-window (n k outs)
  (if (zp n)
      nil
    (cons (fq565-uart-shell-service-at k outs)
          (fq565-uart-shell-service-window (1- n) (+ 2 k) outs))))

(local
 (defthm fq565-uart-shell-service-produces-defined-machine-bits
   (let ((service (fq565-uart-shell-to-machine-service shell snapshot)))
     (implies (fq565-uart-shell-service-defined-p shell)
              (and (unsigned-byte-p 1 (first service)) (unsigned-byte-p 1 (second service)))))
   :hints (("Goal" :in-theory (enable fq565-uart-shell-service-defined-p fq565-uart-shell-to-machine-service
                                     fq565-uart-machine-service-from-shell)))
   :rule-classes nil))

(local
 (defthm fq565-uart-derived-machine-service-exactly-matches-the-physical-bridge
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-uart-with-serializer-at k outs))
        (shell (fq565-uart-shell-service-at k outs)))
     (implies (and (natp k) (fq565-uart-with-shell-clock k envs outs)
                   (fq565-uart-with-serializer-defined-p snapshot))
              (equal (fq565-uart-machine-service-at k outs)
                     (fq565-uart-shell-to-machine-service shell snapshot))))
   :hints (("Goal"
            :use ((:instance fq565-g50-all-uart-machine-service-samples-follow-the-guarded-shell
                    (base-cycle k)))
            :in-theory (e/d (fq565-uart-with-shell-clock fq565-uart-shell-to-machine-service
                             fq565-uart-machine-service-at fq565-uart-shell-service-at fq565-uart-shell-service-pin
                             fq565-uart-with-serializer-at fq565-uart-pin-and-control-at
                             fq565-uart-receiver-and-request-at fq565-uart-with-serializer-defined-p
                             fq565-uart-pin-and-control-defined-p fq565-uart-bridge-control-defined-p
                             fq565-uart-bridge-control-at fq565-uart-bridge-control-pin fq565-uart-shell-service-defined-p
                             fq468-clock fq468-outputs fq468-projection-tile-pin
                             (:e fq565-uart-shell-service-ports-fsm-output-map)
                             (:e fq565-uart-bridge-control-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-native-shell-contacts-supply-the-defined-serializer-clock
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-uart-with-serializer-at k outs)))
     (implies (and (natp k) (fq565-uart-with-shell-clock k envs outs)
                   (fq565-uart-with-serializer-defined-p snapshot))
              (fq565-uart-with-serializer-clock k envs outs)))
   :hints (("Goal"
            :use (fq565-uart-derived-machine-service-exactly-matches-the-physical-bridge
                  (:instance fq565-uart-shell-service-produces-defined-machine-bits
                    (shell (fq565-uart-shell-service-at k (fq468-outputs envs initst)))
                    (snapshot (fq565-uart-with-serializer-at k (fq468-outputs envs initst)))))
            :in-theory (e/d (fq565-uart-with-shell-clock fq565-uart-with-serializer-clock)
                            ((tau-system) fq468-outputs fq565-uart-machine-service-at
                             fq565-uart-shell-to-machine-service fq565-uart-shell-service-defined-p
                             fq565-uart-with-serializer-defined-p fq565-uart-with-serializer-at))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-joint-uart-control-uses-the-native-guarded-shell-service-on-each-clock
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-with-serializer-at k outs))
       (end (fq565-uart-with-serializer-at (+ 2 k) outs))
       (shell (fq565-uart-shell-service-at k outs)))
    (implies (and (natp k) (fq565-uart-with-shell-clock k envs outs)
                  (fq565-uart-with-serializer-defined-p snapshot))
             (and (fq565-uart-with-serializer-clock k envs outs)
                  (equal (fq565-uart-machine-service-at k outs)
                         (fq565-uart-shell-to-machine-service shell snapshot))
                  (fq565-uart-with-serializer-defined-p end)
                  (equal end (fq565-uart-with-shell-step (fq468-uart-rx-pad-input k envs) shell snapshot)))))
  :hints (("Goal"
           :use (fq565-uart-derived-machine-service-exactly-matches-the-physical-bridge
                 fq565-uart-native-shell-contacts-supply-the-defined-serializer-clock
                 fq565-g50-joint-uart-and-serializer-advance-without-a-transmit-ready-premise)
           :in-theory (union-theories (theory 'minimal-theory) '(fq565-uart-with-shell-step))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq565-g50-uart-control-follows-the-sampled-rx-and-native-shell-history
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-with-serializer-at k outs))
       (samples (fq468-uart-rx-input-window n k envs))
       (shell (fq565-uart-shell-service-window n k outs))
       (end (fq565-uart-with-serializer-at (+ k (* 2 n)) outs)))
    (implies (and (natp n) (natp k) (fq565-uart-with-shell-window n k envs outs)
                  (fq565-uart-with-serializer-defined-p snapshot))
             (and (fq565-uart-with-serializer-window n k envs outs)
                  (equal (fq565-uart-machine-service-window n k outs)
                         (fq565-uart-derive-machine-services samples shell snapshot))
                  (fq565-uart-with-serializer-defined-p end)
                  (equal end (fq565-uart-run-with-shell samples shell snapshot)))))
  :hints (("Goal"
           :induct (fq565-uart-with-shell-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-uart-with-serializer-at
                               fq565-uart-with-serializer-defined-p fq565-uart-with-serializer-clock
                               fq565-uart-with-shell-clock fq565-uart-with-shell-step fq565-uart-shell-service-at
                               fq565-uart-machine-service-at fq565-uart-shell-to-machine-service fq468-uart-rx-pad-input)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq565-g50-joint-uart-control-uses-the-native-guarded-shell-service-on-each-clock
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq565-uart-reset-gives-a-natural-live-sample
   (implies (natp reset) (natp (+ 2 reset)))
   :rule-classes nil))

(defthm fq565-g50-uart-control-and-handshakes-follow-from-reset-rx-and-native-shell-history
  (b* ((outs (fq468-outputs envs initst))
       (start (+ 2 reset))
       (samples (fq468-uart-rx-input-window n start envs))
       (shell (fq565-uart-shell-service-window n start outs))
       (end (fq565-uart-with-serializer-at (+ start (* 2 n)) outs)))
    (implies (and (natp n) (natp reset)
                  (fq565-uart-with-serializer-reset-clock reset envs outs)
                  (fq565-uart-with-shell-window n start envs outs))
             (and (fq565-uart-with-serializer-window n start envs outs)
                  (equal (fq565-uart-machine-service-window n start outs)
                         (fq565-uart-derive-machine-services samples shell *fq565-uart-initial-with-serializer*))
                  (fq565-uart-with-serializer-defined-p end)
                  (equal end (fq565-uart-run-with-shell samples shell *fq565-uart-initial-with-serializer*)))))
  :hints (("Goal"
           :use (fq565-uart-reset-gives-a-natural-live-sample
                 (:instance fq565-g50-board-reset-initializes-the-full-uart-control-and-serializer (k reset))
                 (:instance fq565-g50-uart-control-follows-the-sampled-rx-and-native-shell-history
                   (k (+ 2 reset))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
