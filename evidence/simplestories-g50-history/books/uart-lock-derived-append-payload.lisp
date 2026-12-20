(in-package "SV")

(include-book "uart-append-command-token-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-lock-derived-step-transfer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq565-uart-native-append-at (k outs)
  (let ((offer (fq468-shell-prefix-pin 'append-seen k outs)))
    (list offer (fq468-shell-prefix-pin 'append-take k outs)
          (if (equal offer 1) (fq468-shell-prefix-pin 'token-seen k outs) 0))))

(defund fq565-uart-modeled-append-from-lock-state (snapshot lock ready)
  (b* (((list (list bridge &) token) snapshot)
       (control (third bridge))
       (offer (and (equal (first control) 1) (equal (second control) 0)
                   (equal (logtail 1 (third lock)) 1))))
    (list (if offer 1 0) (if offer ready 0) (if offer token 0))))

(local
 (defthm fq565-uart-bridge-and-payload-views-use-the-same-board-clock
   (equal (fq565-uart-command-token-ports-fsm-constraints)
          (fq565-uart-bridge-control-ports-fsm-constraints))
   :hints (("Goal"
            :in-theory (enable (:e fq565-uart-command-token-ports-fsm-constraints)
                               (:e fq565-uart-bridge-control-ports-fsm-constraints))))))

(local
 (defthm fq565-uart-shell-service-window-supplies-every-payload-clock
   (implies (fq565-uart-with-shell-window n k envs outs)
            (fq565-uart-with-command-token-window n k envs outs))
   :hints (("Goal"
            :induct (fq565-uart-with-shell-window n k envs outs)
            :in-theory (enable fq565-uart-with-shell-clock fq565-uart-with-command-token-clock)))
   :rule-classes nil))

(local
 (defthm fq565-uart-lock-reset-supplies-the-command-token-reset-clock
   (implies (fq565-uart-shell-with-lock-reset-clock k envs outs)
            (fq565-uart-with-command-token-reset-clock k envs outs))
   :hints (("Goal"
            :in-theory (enable fq565-uart-shell-with-lock-reset-clock fq565-uart-with-command-token-reset-clock
                               fq565-uart-with-serializer-reset-clock fq565-uart-pin-and-control-reset-clock)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-defined-lock-and-command-payload-determine-the-native-append
   (b* ((outs (fq468-outputs envs initst))
        (uart (fq565-uart-with-command-token-at k outs))
        (lock (fq565-board-lock-release-at k outs)))
     (implies (and (natp k) (fq565-uart-shell-with-lock-clock k envs outs)
                   (fq565-uart-with-command-token-defined-p uart)
                   (fq565-board-lock-release-defined-p lock))
              (equal (fq565-uart-native-append-at k outs)
                     (fq565-uart-modeled-append-from-lock-state
                      uart lock (second (fq565-uart-shell-service-without-active-at k outs))))))
   :hints (("Goal"
            :use ((:instance fq565-g50-the-native-append-transfer-carries-the-uart-command-token (base-cycle k))
                  (:instance fq565-g50-model-lock-synchronization-and-activation-follow-the-sampled-lock-and-terminal
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance bitops::unsigned-byte-p-of-logtail (acl2::size1 1) (acl2::size 1)
                    (acl2::i (third (fq565-board-lock-release-at k (fq468-outputs envs initst))))))
            :in-theory (e/d (fq565-uart-shell-with-lock-clock fq565-uart-with-command-token-at
                             fq565-uart-with-command-token-defined-p fq565-uart-with-serializer-at
                             fq565-uart-with-serializer-defined-p fq565-uart-pin-and-control-at
                             fq565-uart-pin-and-control-defined-p fq565-uart-receiver-and-request-at
                             fq565-uart-bridge-control-at fq565-uart-bridge-control-defined-p
                             fq565-uart-bridge-control-pin fq565-uart-command-token-pin
                             fq565-uart-native-append-at fq468-shell-prefix-pin fq565-uart-modeled-append-from-lock-state
                             fq565-uart-shell-service-without-active-at fq565-uart-shell-service-pin
                             fq565-board-lock-release-clock fq565-board-lock-release-at
                             fq565-board-lock-release-defined-p fq565-board-lock-release-pin fq565-board-lock-pad
                             fq468-clock fq468-outputs fq468-projection-tile-pin
                             (:e fq565-uart-native-append-token-ports-fsm-constraints)
                             (:e fq565-uart-shell-service-ports-fsm-constraints)
                             (:e fq565-uart-shell-service-ports-fsm-output-map)
                             (:e fq565-uart-command-token-ports-fsm-output-map)
                             (:e fq565-uart-bridge-control-ports-fsm-output-map)
                             (:e fq565-board-lock-release-ports-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p logtail
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defund fq565-uart-lock-rooted-append-selection (reset n envs outs)
  (b* ((start (+ 2 reset))
       (k (+ start (* 2 n)))
       (history (fq565-board-lock-history n start envs outs))
       (shell (fq565-uart-shell-service-with-modeled-activation
               history (fq565-uart-shell-service-without-active-window n start outs) '(0 0 0)))
       (uart (fq565-uart-run-with-command-token
              (fq468-uart-rx-input-window n start envs) shell (list *fq565-uart-initial-with-serializer* 0)))
       (lock (fq565-board-lock-run history '(0 0 0))))
    (fq565-uart-modeled-append-from-lock-state
     uart lock (second (fq565-uart-shell-service-without-active-at k outs)))))

(local
 (defthm fq565-uart-append-selection-clock-from-reset-is-natural
   (implies (and (natp reset) (natp n))
            (natp (+ (+ 2 reset) (* 2 n))))
   :rule-classes nil))

(defthm fq565-g50-the-reset-and-lock-rooted-uart-model-derives-the-native-append-token-and-transfer
  (b* ((outs (fq468-outputs envs initst))
       (start (+ 2 reset))
       (k (+ start (* 2 n))))
    (implies (and (natp n) (natp reset) (fq565-uart-shell-with-lock-reset-clock reset envs outs)
                  (fq565-uart-shell-with-lock-window n start envs outs)
                  (fq565-uart-shell-with-lock-clock k envs outs))
             (equal (fq565-uart-native-append-at k outs)
                    (fq565-uart-lock-rooted-append-selection reset n envs outs))))
  :hints (("Goal"
           :use (fq565-uart-append-selection-clock-from-reset-is-natural
                 fq565-g50-uart-shell-history-uses-activation-derived-from-board-reset
                 fq565-g50-the-uart-command-token-follows-the-reset-rooted-rx-and-shell-history
                 (:instance fq565-uart-shell-service-window-supplies-every-payload-clock
                   (k (+ 2 reset)) (outs (fq468-outputs envs initst)))
                 (:instance fq565-uart-lock-reset-supplies-the-command-token-reset-clock
                   (k reset) (outs (fq468-outputs envs initst)))
                 (:instance fq565-uart-defined-lock-and-command-payload-determine-the-native-append
                   (k (+ (+ 2 reset) (* 2 n)))))
           :in-theory (union-theories (theory 'minimal-theory) '(fq565-uart-lock-rooted-append-selection))
           :do-not-induct t))
  :rule-classes nil)
