(in-package "SV")

(include-book "shell-tape-visible-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-clear-prefix-release" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-current-epoch-probes-observe-the-physical-shell-count-and-fault
  (let ((count (fq468-tape-pin 'count-seen k outs)))
    (and (equal (fq468-shell-prefix-pin 'tape-seen k outs) count)
         (equal (fq468-shell-prefix-pin 'next-tape k outs) count)
         (equal (fq468-shell-clear-drain-pin 'tape-seen k outs) count)
         (equal (fq468-shell-prefix-pin 'next-fail k outs)
                (fq468-shell-tape-count-pin 'fail-seen k outs))))
  :hints (("Goal"
           :in-theory (e/d (fq468-tape-pin fq468-shell-prefix-pin fq468-shell-clear-drain-pin
                            fq468-shell-tape-count-pin
                            (:e fq468-first-tape-edge-fsm-output-map)
                            (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                            (:e fq468-shell-clear-drain-ports-fsm-output-map)
                            (:e fq468-shell-tape-count-ports-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-replay-step-keeps-the-healthy-tape-bound
  (let* ((outs (fq468-outputs envs initst))
         (slot (fq468-shell-prefix-pin 'committed-seen k outs))
         (read (+ 2 k)))
    (implies (fq468-shell-prefix-replay-step-clock k envs outs)
             (and (natp slot) (< slot 2048)
                  (< slot (fq468-tape-pin 'count-seen read outs))
                  (equal (fq468-shell-tape-count-pin 'fail-seen read outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-idle-shell-admits-append-or-step-using-its-actual-prefix
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-current-epoch-probes-observe-the-physical-shell-count-and-fault
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-current-epoch-probes-observe-the-physical-shell-count-and-fault
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-shell-prefix-replay-step-clock fq468-shell-prefix-pin fq468-clock
                            fq468-outputs unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take fq468-terminal-prefixes-match (:e fq468-terminal-prefixes-match)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-step-replays-a-legal-token-promoted-in-its-current-epoch
  (let* ((outs (fq468-outputs envs initst))
         (step (+ epoch (* 2 wait)))
         (read (+ 2 step))
         (slot (fq468-shell-prefix-pin 'committed-seen step outs))
         (word (fq468-shell-visible-tape-model-word (+ 1 wait) slot epoch envs outs nil)))
    (implies (and (natp epoch) (natp wait)
                  (equal (fq468-tape-pin 'count-seen epoch outs) 0)
                  (fq468-shell-live-tape-window (+ 1 wait) epoch envs outs)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq468-clock (fq468-first-tape-edge-fsm-constraints) read envs outs))
             (and (equal (fq468-shell-prefix-pin 'step-take step outs) 1)
                  (unsigned-byte-p 12 word) (< word 4019)
                  (equal (fq468-tape-pin 'read-token (+ 2 read) outs) word))))
  :hints
  (("Goal"
    :use ((:instance fq468-g50-replay-step-keeps-the-healthy-tape-bound (k (+ epoch (* 2 wait))))
          (:instance fq468-g50-healthy-live-tape-sample-has-no-earlier-fault-in-its-epoch
            (k epoch) (n (+ 1 wait)))
          (:instance fq468-g50-live-tape-prefix-contains-only-words-installed-in-its-epoch
            (k epoch) (n (+ 1 wait)) (prior nil)
            (slot (fq468-shell-prefix-pin 'committed-seen (+ epoch (* 2 wait)) (fq468-outputs envs initst))))
          (:instance fq468-g50-public-step-replay-latches-the-token-at-its-committed-prefix
            (k (+ epoch (* 2 wait)))))
    :in-theory (disable (tau-system) fq468-outputs fq468-shell-prefix-pin fq468-tape-pin
                        fq468-shell-tape-count-pin fq468-tape-watched-word
                        fq468-shell-prefix-replay-step-clock fq468-shell-visible-tape-model-word
                        fq468-shell-live-tape-window fq468-shell-healthy-live-tape-window
                        fq468-clock)
    :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-clear-then-step-uses-a-token-written-in-the-new-tape-epoch
  (let* ((outs (fq468-outputs envs initst))
         (last (+ 2 clear (* 2 drain-stalls)))
         (epoch (+ 2 last))
         (step (+ epoch (* 2 wait)))
         (read (+ 2 step))
         (slot (fq468-shell-prefix-pin 'committed-seen step outs))
         (word (fq468-shell-visible-tape-model-word (+ 1 wait) slot epoch envs outs nil)))
    (implies (and (natp clear) (natp drain-stalls) (natp wait)
                  (fq468-shell-qualified-clear-pulse clear envs outs)
                  (fq468-shell-clear-drain-history drain-stalls (+ 2 clear) envs outs)
                  (equal (fq468-shell-clear-drain-pin 'match-seen last outs) 1)
                  (fq468-shell-live-tape-window (+ 1 wait) epoch envs outs)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq468-clock (fq468-first-tape-edge-fsm-constraints) read envs outs))
             (and (equal (fq468-shell-prefix-pin 'step-take step outs) 1)
                  (unsigned-byte-p 12 word) (< word 4019)
                  (equal (fq468-tape-pin 'read-token (+ 2 read) outs) word))))
  :hints
  (("Goal"
    :use ((:instance fq468-g50-clear-and-service-drain-return-a-fresh-command-prefix
            (k clear) (stalls drain-stalls))
          (:instance fq468-current-epoch-probes-observe-the-physical-shell-count-and-fault
            (k (+ 2 (+ 2 clear (* 2 drain-stalls)))) (outs (fq468-outputs envs initst)))
          (:instance fq468-g50-step-replays-a-legal-token-promoted-in-its-current-epoch
            (epoch (+ 2 (+ 2 clear (* 2 drain-stalls))))))
    :in-theory (e/d (fq468-shell-empty-prefix-state)
                    ((tau-system) fq468-outputs fq468-shell-prefix-pin fq468-tape-pin
                     fq468-shell-clear-drain-pin fq468-shell-qualified-clear-pulse fq468-shell-clear-drain-history
                     fq468-shell-prefix-replay-step-clock fq468-shell-visible-tape-model-word
                     fq468-shell-live-tape-window fq468-clock))
    :do-not-induct t))
  :rule-classes nil)
