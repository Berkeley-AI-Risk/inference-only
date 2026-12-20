(in-package "SV")

(include-book "shell-current-epoch-step-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "step-replay-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (defthm fq468-current-epoch-embedding-probes-observe-the-same-shell-and-child
  (and (equal (fq468-shell-prefix-pin 'next-phase k outs) (fq468-step-pin 'phase-seen k outs))
       (equal (fq468-shell-prefix-pin 'next-fail k outs) (fq468-step-pin 'fail-seen k outs))
       (equal (fq468-step-pin 'next-phase k outs) (fq468-step-pin 'phase-seen k outs))
       (equal (fq468-step-pin 'next-fail k outs) (fq468-step-pin 'fail-seen k outs))
       (equal (fq468-tape-pin 'read-token k outs) (fq468-step-pin 'latch-seen k outs))
       (equal (fq468-step-pin 'latch-seen k outs) (fq468-embedding-pin 'token-seen k outs))
       (equal (fq468-step-pin 'embed-offer k outs) (fq468-embedding-pin 'valid-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-shell-prefix-pin fq468-step-pin fq468-embedding-pin fq468-tape-pin
                            (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                            (:e fq468-step-replay-edge-fsm-output-map)
                            (:e fq468-embedding-token-edge-fsm-output-map)
                            (:e fq468-first-tape-edge-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defmacro fq468-current-epoch-embedding-clock-theory (&rest extra)
  `(e/d (fq468-embedding-phase fq468-step-pin fq468-live-shell-clock fq468-outputs fq468-clock
          unsigned-byte-p acl2::integer-range-p ,@extra)
         ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
          nth nthcdr take fq468-terminal-prefixes-match (:e fq468-terminal-prefixes-match)
          lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
          (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))))

(local (defthm fq468-g50-epoch-step-enters-the-live-embedding-start-after-reading
  (let* ((outs (fq468-outputs envs initst)) (read (+ 2 step)))
    (implies (and (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq468-live-shell-clock read envs outs))
             (fq468-embedding-phase 2 (+ 2 read) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-idle-shell-admits-append-or-step-using-its-actual-prefix
                   (base-cycle step) (base-cycle+1 (+ 1 step)) (base-cycle+2 (+ 2 step)))
                 (:instance fq468-g50-first-replay-enters-embedding-start
                   (base-cycle (+ 2 step)) (base-cycle+1 (+ 1 (+ 2 step))) (base-cycle+2 (+ 2 (+ 2 step))))
                 (:instance fq468-current-epoch-embedding-probes-observe-the-same-shell-and-child
                   (k (+ 2 step)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-current-epoch-embedding-probes-observe-the-same-shell-and-child
                   (k (+ 2 (+ 2 step))) (outs (fq468-outputs envs initst))))
           :in-theory (fq468-current-epoch-embedding-clock-theory fq468-shell-prefix-replay-step-clock
                                                                fq468-shell-prefix-pin)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-embedding-accepts-the-retained-epoch-token
  (let* ((outs (fq468-outputs envs initst)) (token (fq468-step-pin 'latch-seen k outs)))
    (implies (and (fq468-embedding-phase 2 k outs)
                  (fq468-live-shell-clock k envs outs)
                  (fq468-live-embedding-start k envs outs)
                  (unsigned-byte-p 12 token) (< token 4019))
             (and (equal (fq468-embedding-pin 'accept k outs) 1)
                  (equal (fq468-embedding-pin 'retained-token (+ 2 k) outs) token))))
  :hints (("Goal"
           :use ((:instance fq468-g50-first-embedding-offers-start (base-cycle k))
                 (:instance fq468-g50-embedding-start-is-the-physical-handshake (base-cycle k))
                 (:instance fq468-g50-embedding-latches-the-accepted-token
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-current-epoch-embedding-probes-observe-the-same-shell-and-child
                   (outs (fq468-outputs envs initst))))
           :in-theory (fq468-current-epoch-embedding-clock-theory fq468-embedding-pin fq468-live-embedding-start)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-clear-and-later-step-start-embedding-with-the-new-epoch-token
  (let* ((outs (fq468-outputs envs initst))
         (last (+ 2 clear (* 2 drain-stalls)))
         (epoch (+ 2 last))
         (step (+ epoch (* 2 wait)))
         (read (+ 2 step))
         (ready-wait (+ 2 read))
         (start (fq468-after-clocks embedding-stalls ready-wait))
         (slot (fq468-shell-prefix-pin 'committed-seen step outs))
         (word (fq468-shell-visible-tape-model-word (+ 1 wait) slot epoch envs outs nil)))
    (implies (and (natp clear) (natp drain-stalls) (natp wait)
                  (fq468-shell-qualified-clear-pulse clear envs outs)
                  (fq468-shell-clear-drain-history drain-stalls (+ 2 clear) envs outs)
                  (equal (fq468-shell-clear-drain-pin 'match-seen last outs) 1)
                  (fq468-shell-live-tape-window (+ 1 wait) epoch envs outs)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq468-clock (fq468-first-tape-edge-fsm-constraints) read envs outs)
                  (fq468-live-shell-clock read envs outs)
                  (fq468-embedding-stall-window embedding-stalls ready-wait envs outs)
                  (fq468-live-shell-clock start envs outs)
                  (fq468-live-embedding-start start envs outs))
             (and (equal (fq468-shell-prefix-pin 'step-take step outs) 1)
                  (equal (fq468-embedding-pin 'accept start outs) 1)
                  (equal (fq468-embedding-pin 'retained-token (+ 2 start) outs) word))))
  :hints
  (("Goal"
    :use (fq468-g50-clear-then-step-uses-a-token-written-in-the-new-tape-epoch
          (:instance fq468-g50-epoch-step-enters-the-live-embedding-start-after-reading
            (step (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait))))
          (:instance fq468-g50-stalled-embedding-preserves-the-replayed-input
            (n embedding-stalls)
            (k (+ 2 (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait))))))
          (:instance fq468-current-epoch-embedding-probes-observe-the-same-shell-and-child
            (k (+ 2 (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait)))))
            (outs (fq468-outputs envs initst)))
          (:instance fq468-g50-embedding-accepts-the-retained-epoch-token
            (k (fq468-after-clocks embedding-stalls
                                   (+ 2 (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait))))))))
    :in-theory (theory 'minimal-theory)
    :do-not-induct t))
  :rule-classes nil)
