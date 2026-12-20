(in-package "SV")

(include-book "terminal-layer-five-prefix-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-stream-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-terminal-prefix-pin (name k outs)
  (fq468-frame-buffer-pin (fq468-terminal-prefix-ports-fsm-output-map) name k outs))

(defund fq468-terminal-shell-commit-writeback-clock (k envs outs)
  (let ((rise (+ 1 k)) (after (+ 2 k)))
    (and (fq468-clock (fq468-terminal-layer-five-shell-ports-fsm-constraints) k envs outs)
         (lhprobe-constraintlist-overridemux-eval (fq468-terminal-prefix-ports-fsm-constraints)
                                                (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (equal (fq468-terminal-layer-five-shell-pin 'reset-low-seen k outs) 1)
         (equal (fq468-terminal-layer-five-shell-pin 'reset-rise-seen rise outs) 1)
         (equal (fq468-terminal-layer-five-shell-pin 'reset-after-seen after outs) 1)
         (equal (fq468-terminal-layer-five-shell-pin 'clear-seen k outs) 0)
         (equal (fq468-terminal-layer-five-shell-pin 'clear-rise-seen rise outs) 0)
         (equal (fq468-terminal-layer-five-shell-pin 'locked-seen k outs) 1)
         (equal (fq468-terminal-layer-five-shell-pin 'upstream-seen k outs) 0)
         (equal (fq468-terminal-layer-five-shell-pin 'child-seen k outs) 0)
         (equal (fq468-terminal-layer-five-shell-pin 'lock-fault-seen k outs) 0)
         (equal (fq468-terminal-layer-five-shell-pin 'watchdog-seen k outs) 0)
         (equal (fq468-terminal-layer-five-shell-pin 'public-fault-seen k outs) 0)
         (equal (fq468-terminal-layer-five-shell-pin 'private-fault-seen k outs) 0)
         (equal (fq468-terminal-layer-five-shell-pin 'fail-seen k outs) 0)
         (equal (fq468-terminal-layer-five-shell-pin 'phase-seen k outs) 10)
         (equal (fq468-terminal-layer-five-shell-pin 'busy-seen k outs) 0)
         (unsigned-byte-p 1 (fq468-terminal-layer-five-shell-pin 'done-seen k outs))
         (unsigned-byte-p 1 (fq468-terminal-layer-five-shell-pin 'hidden-seen k outs))
         (unsigned-byte-p 12 (fq468-terminal-layer-five-shell-pin 'committed-seen k outs))
         (unsigned-byte-p 12 (fq468-terminal-layer-five-shell-pin 'tape-seen k outs))
         (unsigned-byte-p 11 (fq468-terminal-layer-five-shell-pin 'position-seen k outs))
         (unsigned-byte-p 72 (fq468-terminal-prefix-pin 'prefixes-seen k outs)))))

(local (defthm fq468-terminal-prefix-check-uses-the-actual-shell-commit-pins
  (and (equal (fq468-terminal-prefix-pin 'next-matches k outs)
              (fq468-terminal-layer-five-shell-pin 'prefixes-seen k outs))
       (equal (fq468-terminal-prefix-pin 'position-seen k outs)
              (fq468-terminal-layer-five-shell-pin 'position-seen k outs)))
  :hints (("Goal"
           :in-theory (enable fq468-terminal-prefix-pin fq468-terminal-layer-five-shell-pin
                              fq468-frame-buffer-pin (:e fq468-terminal-prefix-ports-fsm-output-map)
                              (:e fq468-terminal-layer-five-shell-ports-fsm-output-map))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-shell-uses-the-six-committed-prefixes-to-replay-or-start-final-rms
  (let* ((outs (fq468-outputs envs initst))
         (after (+ 2 k))
         (prefixes (fq468-terminal-prefix-pin 'prefixes-seen k outs))
         (position (fq468-terminal-layer-five-shell-pin 'position-seen k outs))
         (count (+ 1 position))
         (tape (fq468-terminal-layer-five-shell-pin 'tape-seen k outs))
         (good (fq468-terminal-prefixes-match 6 prefixes count))
         (replay-more (< count tape)))
    (implies (fq468-terminal-shell-commit-writeback-clock k envs outs)
             (if good
                 (and (equal (fq468-terminal-layer-five-shell-pin 'phase-seen after outs) (if replay-more 1 11))
                      (equal (fq468-terminal-layer-five-shell-pin 'committed-seen after outs) count)
                      (equal (fq468-terminal-layer-five-shell-pin 'position-seen after outs)
                             (if replay-more count position))
                      (equal (fq468-terminal-layer-five-shell-pin 'hidden-seen after outs) 1)
                      (equal (fq468-terminal-layer-five-shell-pin 'fail-seen after outs) 0))
               (and (equal (fq468-terminal-layer-five-shell-pin 'phase-seen after outs) 31)
                    (equal (fq468-terminal-layer-five-shell-pin 'fail-seen after outs) 1)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-shell-commit-check-compares-all-six-physical-prefixes (base-cycle k))
                 (:instance fq468-g50-shell-finishes-a-committed-layer-five-frame-or-replays-the-next-position
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-terminal-prefix-check-uses-the-actual-shell-commit-pins
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-terminal-shell-commit-writeback-clock fq468-terminal-prefix-pin
                            fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin fq468-clock
                            fq468-outputs unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            fq468-terminal-prefixes-match (:e fq468-terminal-prefixes-match)
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
