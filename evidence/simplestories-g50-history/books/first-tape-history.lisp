(in-package "SV")

(include-book "first-tape-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-tape-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-first-tape-edge-fsm-output-map))) (nth k outs)))

(defund fq468-tape-zero (k outs)
  (4vec-part-select 24576 12 (fq468-tape-pin 'tape-seen k outs)))

(defund fq468-tape-store (k envs outs)
  (and (fq468-clock (fq468-first-tape-edge-fsm-constraints) k envs outs)
       (equal (fq468-tape-pin 'append-seen k outs) 1)
       (equal (fq468-tape-pin 'count-seen k outs) 0)
       (unsigned-byte-p 12 (fq468-tape-pin 'token-seen k outs))))

(defund fq468-tape-excludes-zero (k envs outs)
  (let ((count (fq468-tape-pin 'count-seen k outs))
        (append (fq468-tape-pin 'append-seen k outs))
        (commit (fq468-tape-pin 'commit-seen k outs)))
    (and (fq468-clock (fq468-first-tape-edge-fsm-constraints) k envs outs)
         (unsigned-byte-p 12 count)
         (unsigned-byte-p 1 append)
         (unsigned-byte-p 1 commit)
         (or (not (equal count 0)) (and (equal append 0) (equal commit 0))))))

(defund fq468-tape-replay-zero (k envs outs)
  (and (fq468-clock (fq468-first-tape-edge-fsm-constraints) k envs outs)
       (equal (fq468-tape-pin 'phase-seen k outs) 1)
       (equal (fq468-tape-pin 'position-seen k outs) 0)))

(defun fq468-tape-zero-window (n k envs outs)
  (if (zp n) t
    (and (fq468-tape-excludes-zero k envs outs)
         (fq468-tape-zero-window (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-tape-rails-are-bounded
  (let ((tape (fq468-tape-pin 'tape-seen k outs)))
    (and (unsigned-byte-p 24588 (4vec->upper tape))
         (unsigned-byte-p 24588 (4vec->lower tape))
         (equal (4vec (4vec->upper tape) (4vec->lower tape)) tape)))
  :hints (("Goal" :in-theory (enable fq468-tape-pin lhs-eval-zx 4vec-concat 4vec-zero-ext)))
  :rule-classes nil))

(local (defthm fq468-tape-clock-index
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defmacro fq468-tape-edge-theory (&rest names)
  `(e/d (fq468-outputs fq468-clock fq468-tape-pin fq468-tape-zero ,@names)
        (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
         4vec-part-select 4vec 4vec->upper 4vec->lower
         svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval)))

(local (defthm fq468-tape-physical-append-sets-zero
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-tape-store k envs outs)
             (equal (fq468-tape-zero (+ 2 k) outs) (fq468-tape-pin 'token-seen k outs))))
  :hints (("Goal" :use (fq468-tape-clock-index
                        (:instance fq468-g50-accepted-append-writes-empty-tape
                          (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (fq468-tape-edge-theory fq468-tape-store) :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tape-last-writer-survives-one-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-tape-excludes-zero k envs outs) (integerp (fq468-tape-zero k outs)))
             (equal (fq468-tape-zero (+ 2 k) outs) (fq468-tape-zero k outs))))
  :hints (("Goal" :use (fq468-tape-clock-index
                        (:instance fq468-tape-rails-are-bounded (outs (fq468-outputs envs initst)))
                        (:instance fq468-g50-tape-zero-retains-the-last-word
                          (base-cycle k) (base-cycle+2 (+ 2 k))
                          (hi (4vec->upper (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))
                          (lo (4vec->lower (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))))
           :in-theory (fq468-tape-edge-theory fq468-tape-excludes-zero) :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-tape-zero-retains-the-last-append-until-replay
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-tape-zero-window n k envs outs) (integerp (fq468-tape-zero k outs)))
             (equal (fq468-tape-zero (fq468-after-clocks n k) outs) (fq468-tape-zero k outs))))
  :hints (("Goal" :induct (fq468-tape-zero-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-tape-zero-window fq468-after-clocks)
                           (fq468-tape-excludes-zero fq468-tape-zero fq468-outputs fsm-eval g50-candidate-board-fsm)))
          ("Subgoal *1/2" :use fq468-tape-last-writer-survives-one-clock :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-tape-replay-latches-the-watched-word
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-tape-replay-zero k envs outs) (integerp (fq468-tape-zero k outs)))
             (equal (fq468-tape-pin 'read-token (+ 2 k) outs) (fq468-tape-zero k outs))))
  :hints (("Goal" :use (fq468-tape-clock-index
                        (:instance fq468-tape-rails-are-bounded (outs (fq468-outputs envs initst)))
                        (:instance fq468-g50-replay-zero-loads-the-written-tape-word
                          (base-cycle k) (base-cycle+2 (+ 2 k))
                          (hi (4vec->upper (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))
                          (lo (4vec->lower (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))))
           :in-theory (fq468-tape-edge-theory fq468-tape-replay-zero) :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tape-append-word-is-defined
  (implies (fq468-tape-store k envs outs) (integerp (fq468-tape-pin 'token-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-tape-store unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(defthm fq468-g50-append-to-empty-tape-determines-the-replayed-token
  (let* ((outs (fq468-outputs envs initst))
         (read (fq468-after-clocks gap (+ 2 k))))
    (implies (and (fq468-tape-store k envs outs)
                  (fq468-tape-zero-window gap (+ 2 k) envs outs)
                  (fq468-tape-replay-zero read envs outs))
             (equal (fq468-tape-pin 'read-token (+ 2 read) outs)
                    (fq468-tape-pin 'token-seen k outs))))
  :hints (("Goal" :use (fq468-tape-physical-append-sets-zero
                        (:instance fq468-tape-append-word-is-defined (outs (fq468-outputs envs initst)))
                        (:instance fq468-g50-tape-zero-retains-the-last-append-until-replay (k (+ 2 k)) (n gap))
                        (:instance fq468-tape-replay-latches-the-watched-word (k (fq468-after-clocks gap (+ 2 k)))))
           :in-theory (theory 'minimal-theory) :do-not-induct t))
  :rule-classes nil)
