(in-package "SV")

(include-book "step-replay-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-step-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-step-replay-edge-fsm-output-map))) (nth k outs)))

(defund fq468-embedding-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-embedding-token-edge-fsm-output-map))) (nth k outs)))

(defund fq468-live-shell-clock (k envs outs)
  (and (fq468-clock (fq468-step-replay-edge-fsm-constraints) k envs outs)
       (equal (fq468-step-pin 'reset-seen k outs) 1)
       (equal (fq468-step-pin 'rise-reset-seen (+ 1 k) outs) 1)
       (equal (fq468-step-pin 'after-reset-seen (+ 2 k) outs) 1)
       (equal (fq468-step-pin 'clear-seen k outs) 0)
       (equal (fq468-step-pin 'lock-seen k outs) 1)
       (equal (fq468-step-pin 'upstream-seen k outs) 0)
       (equal (fq468-step-pin 'child-fault-seen k outs) 0)
       (equal (fq468-step-pin 'lock-fault-seen k outs) 0)
       (equal (fq468-step-pin 'watchdog-seen k outs) 0)
       (equal (fq468-step-pin 'public-fault-seen k outs) 0)
       (equal (fq468-step-pin 'private-fault-seen k outs) 0)))

(defund fq468-first-idle (count k outs)
  (and (equal (fq468-step-pin 'phase-seen k outs) 0)
       (equal (fq468-step-pin 'owner-seen k outs) 0)
       (equal (fq468-step-pin 'fail-seen k outs) 0)
       (equal (fq468-step-pin 'count-seen k outs) count)
       (equal (fq468-step-pin 'committed-seen k outs) 0)))

(defund fq468-idle-command-clock (k envs outs)
  (and (fq468-live-shell-clock k envs outs)
       (equal (fq468-step-pin 'prefixes-seen k outs) 1)))

(defund fq468-embedding-phase (phase k outs)
  (and (equal (fq468-step-pin 'phase-seen k outs) phase)
       (equal (fq468-step-pin 'fail-seen k outs) 0)))

(defun fq468-first-command-gap (n k envs outs)
  (if (zp n) t
    (and (fq468-idle-command-clock k envs outs)
         (equal (fq468-step-pin 'append-event k outs) 0)
         (equal (fq468-step-pin 'step-event k outs) 0)
         (fq468-first-command-gap (1- n) (+ 2 k) envs outs))))

(defun fq468-embedding-stall-window (n k envs outs)
  (if (zp n) t
    (and (fq468-live-shell-clock k envs outs)
         (equal (fq468-step-pin 'embed-ready-seen k outs) 0)
         (fq468-embedding-stall-window (1- n) (+ 2 k) envs outs))))

(defund fq468-live-embedding-start (k envs outs)
  (and (fq468-clock (fq468-embedding-token-edge-fsm-constraints) k envs outs)
       (equal (fq468-embedding-pin 'ready-seen k outs) 1)
       (equal (fq468-embedding-pin 'child-state-seen k outs) 0)
       (equal (fq468-embedding-pin 'fault-seen k outs) 0)
       (equal (fq468-embedding-pin 'clear-seen k outs) 0)
       (equal (fq468-embedding-pin 'reset-seen k outs) 1)
       (equal (fq468-embedding-pin 'rise-reset-seen (+ 1 k) outs) 1)
       (equal (fq468-embedding-pin 'after-reset-seen (+ 2 k) outs) 1)))

(local (defthm fq468-step-clock-index
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-step-observers-agree
  (and (equal (fq468-step-pin 'next-phase k outs) (fq468-step-pin 'phase-seen k outs))
       (equal (fq468-step-pin 'next-fail k outs) (fq468-step-pin 'fail-seen k outs))
       (equal (fq468-step-pin 'next-count k outs) (fq468-step-pin 'count-seen k outs))
       (equal (fq468-step-pin 'next-owner k outs) (fq468-step-pin 'owner-seen k outs))
       (equal (fq468-step-pin 'next-committed k outs) (fq468-step-pin 'committed-seen k outs))
       (equal (fq468-step-pin 'next-latch k outs) (fq468-step-pin 'latch-seen k outs))
       (equal (fq468-step-pin 'phase-seen k outs) (fq468-tape-pin 'phase-seen k outs))
       (equal (fq468-step-pin 'next-position k outs) (fq468-tape-pin 'position-seen k outs))
       (equal (fq468-step-pin 'latch-seen k outs) (fq468-tape-pin 'read-token k outs))
       (equal (fq468-step-pin 'embed-offer k outs) (fq468-embedding-pin 'valid-seen k outs))
       (equal (fq468-step-pin 'latch-seen k outs) (fq468-embedding-pin 'token-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-step-pin fq468-tape-pin fq468-embedding-pin)))
  :rule-classes nil))

(defmacro fq468-step-edge-theory (&rest names)
  `(e/d (fq468-outputs fq468-clock fq468-step-pin fq468-live-shell-clock ,@names)
        (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
         svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval)))

(local (defthm fq468-step-unsigned-bit-constant
  (and (unsigned-byte-p 1 0) (unsigned-byte-p 1 1)
       (unsigned-byte-p 12 0) (unsigned-byte-p 12 1)
       (unsigned-byte-p 5 2))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthm fq468-idle-count-follows-the-accepted-append
  (let ((outs (fq468-outputs envs initst)) (append (fq468-step-pin 'append-event k (fq468-outputs envs initst))))
    (implies (and (fq468-idle-command-clock k envs outs)
                  (fq468-first-idle count k outs)
                  (unsigned-byte-p 12 count) (< count 2048)
                  (or (equal append 0) (equal append 1))
                  (equal (fq468-step-pin 'step-event k outs) 0))
             (fq468-first-idle (+ count append) (+ 2 k) outs)))
  :hints (("Goal" :use (fq468-step-clock-index
                        (:instance fq468-g50-idle-append-advances-only-the-tape-count
                          (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                        (:instance fq468-step-observers-agree (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (fq468-step-edge-theory fq468-idle-command-clock fq468-first-idle)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-idle-gap-keeps-the-single-uncommitted-token
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-first-idle 1 k outs) (fq468-first-command-gap n k envs outs))
             (fq468-first-idle 1 (fq468-after-clocks n k) outs)))
  :hints (("Goal" :induct (fq468-first-command-gap n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-first-command-gap fq468-after-clocks)
                           (fq468-first-idle fq468-idle-command-clock fq468-step-pin)))
          ("Subgoal *1/2" :use ((:instance fq468-idle-count-follows-the-accepted-append (count 1)))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-step-replay-is-the-zero-tape-read
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-idle-command-clock k envs outs)
                  (fq468-first-idle 1 k outs)
                  (equal (fq468-step-pin 'step-event k outs) 1)
                  (equal (fq468-step-pin 'append-event k outs) 0)
                  (fq468-clock (fq468-first-tape-edge-fsm-constraints) (+ 2 k) envs outs))
             (and (fq468-tape-replay-zero (+ 2 k) envs outs)
                  (fq468-embedding-phase 1 (+ 2 k) outs))))
  :hints (("Goal" :use (fq468-step-clock-index
                        (:instance fq468-g50-first-accepted-step-starts-replay-at-zero
                          (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                        (:instance fq468-step-observers-agree (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (fq468-step-edge-theory fq468-idle-command-clock fq468-first-idle
                                            fq468-tape-replay-zero fq468-embedding-phase fq468-tape-pin)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-replay-advances-to-embedding-start
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-live-shell-clock k envs outs) (fq468-embedding-phase 1 k outs))
             (fq468-embedding-phase 2 (+ 2 k) outs)))
  :hints (("Goal" :use (fq468-step-clock-index
                        (:instance fq468-g50-first-replay-enters-embedding-start
                          (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                        (:instance fq468-step-observers-agree (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (fq468-step-edge-theory fq468-embedding-phase) :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-once-stalled-retains-start-and-token
  (let* ((outs (fq468-outputs envs initst)) (token (fq468-step-pin 'latch-seen k outs)))
    (implies (and (fq468-live-shell-clock k envs outs) (fq468-embedding-phase 2 k outs)
                  (equal (fq468-step-pin 'embed-ready-seen k outs) 0)
                  (unsigned-byte-p 12 token))
             (and (fq468-embedding-phase 2 (+ 2 k) outs)
                  (equal (fq468-step-pin 'latch-seen (+ 2 k) outs) token))))
  :hints (("Goal" :use (fq468-step-clock-index
                        (:instance fq468-g50-first-embedding-waits-for-ready
                          (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                        (:instance fq468-g50-disabled-tape-read-retains-the-latch
                          (base-cycle k) (base-cycle+2 (+ 2 k)))
                        (:instance fq468-step-observers-agree (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (fq468-step-edge-theory fq468-embedding-phase) :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-stalled-embedding-preserves-the-replayed-input
  (let* ((outs (fq468-outputs envs initst)) (token (fq468-step-pin 'latch-seen k outs))
         (start (fq468-after-clocks n k)))
    (implies (and (fq468-embedding-stall-window n k envs outs)
                  (fq468-embedding-phase 2 k outs) (unsigned-byte-p 12 token))
             (and (fq468-embedding-phase 2 start outs)
                  (equal (fq468-step-pin 'latch-seen start outs) token))))
  :hints (("Goal" :induct (fq468-embedding-stall-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-embedding-stall-window fq468-after-clocks)
                           (fq468-embedding-phase fq468-live-shell-clock fq468-step-pin unsigned-byte-p)))
          ("Subgoal *1/2" :use fq468-once-stalled-retains-start-and-token :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-embedding-accepts-the-start-latch
  (let* ((outs (fq468-outputs envs initst)) (token (fq468-step-pin 'latch-seen k outs)))
    (implies (and (fq468-live-shell-clock k envs outs) (fq468-embedding-phase 2 k outs)
                  (fq468-live-embedding-start k envs outs)
                  (unsigned-byte-p 12 token) (< token 4019))
             (and (equal (fq468-embedding-pin 'accept k outs) 1)
                  (equal (fq468-embedding-pin 'retained-token (+ 2 k) outs) token))))
  :hints (("Goal" :use (fq468-step-clock-index
                        (:instance fq468-g50-first-embedding-offers-start (base-cycle k))
                        (:instance fq468-g50-embedding-start-is-the-physical-handshake (base-cycle k))
                        (:instance fq468-g50-embedding-latches-the-accepted-token
                          (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                        (:instance fq468-step-observers-agree (outs (fq468-outputs envs initst))))
           :in-theory (fq468-step-edge-theory fq468-embedding-phase fq468-embedding-pin fq468-live-embedding-start)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-after-one-more-clock
  (equal (fq468-after-clocks (+ 1 (nfix n)) k) (+ 2 (fq468-after-clocks n k)))
  :hints (("Goal" :induct (fq468-after-clocks n k)
           :in-theory (enable fq468-after-clocks))
          ("Subgoal *1/1" :expand ((fq468-after-clocks 1 k)
                                   (fq468-after-clocks 0 (+ 2 k)))))))

(defthm fq468-g50-first-step-supplies-the-accepted-append-token-to-embedding
  (let* ((outs (fq468-outputs envs initst))
         (step (fq468-after-clocks gap (+ 2 k)))
         (read (+ 2 step))
         (wait (+ 2 read))
         (start (fq468-after-clocks stalls wait))
         (token (fq468-tape-pin 'token-seen k outs)))
    (implies (and (fq468-tape-store k envs outs) (unsigned-byte-p 12 token) (< token 4019)
                  (fq468-first-idle 0 k outs)
                  (fq468-idle-command-clock k envs outs)
                  (equal (fq468-step-pin 'append-event k outs) 1)
                  (equal (fq468-step-pin 'step-event k outs) 0)
                  (fq468-first-command-gap gap (+ 2 k) envs outs)
                  (fq468-tape-zero-window (+ 1 (nfix gap)) (+ 2 k) envs outs)
                  (fq468-idle-command-clock step envs outs)
                  (equal (fq468-step-pin 'append-event step outs) 0)
                  (equal (fq468-step-pin 'step-event step outs) 1)
                  (fq468-clock (fq468-first-tape-edge-fsm-constraints) read envs outs)
                  (fq468-live-shell-clock read envs outs)
                  (fq468-embedding-stall-window stalls wait envs outs)
                  (fq468-live-shell-clock start envs outs)
                  (fq468-live-embedding-start start envs outs))
             (and (equal (fq468-embedding-pin 'accept start outs) 1)
                  (equal (fq468-embedding-pin 'retained-token (+ 2 start) outs) token))))
  :hints (("Goal" :use ((:instance fq468-idle-count-follows-the-accepted-append (count 0))
                        (:instance fq468-g50-idle-gap-keeps-the-single-uncommitted-token (n gap) (k (+ 2 k)))
                        (:instance fq468-step-replay-is-the-zero-tape-read (k (fq468-after-clocks gap (+ 2 k))))
                        (:instance fq468-g50-append-to-empty-tape-determines-the-replayed-token
                          (gap (+ 1 (nfix gap))))
                        (:instance fq468-replay-advances-to-embedding-start (k (+ 2 (fq468-after-clocks gap (+ 2 k)))))
                        (:instance fq468-step-observers-agree
                          (k (+ 2 (+ 2 (fq468-after-clocks gap (+ 2 k)))))
                          (outs (fq468-outputs envs initst)))
                        (:instance fq468-g50-stalled-embedding-preserves-the-replayed-input
                          (n stalls) (k (+ 2 (+ 2 (fq468-after-clocks gap (+ 2 k))))))
                        (:instance fq468-embedding-accepts-the-start-latch
                          (k (fq468-after-clocks stalls (+ 2 (+ 2 (fq468-after-clocks gap (+ 2 k))))))))
           :in-theory (union-theories '(fq468-after-one-more-clock fq468-step-unsigned-bit-constant
                                        (:executable-counterpart binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
