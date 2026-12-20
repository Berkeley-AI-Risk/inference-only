(in-package "SV")

(include-book "shell-tape-watched-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-shell-tape-generated-write-clock (slot k envs outs)
  (let ((token (fq468-head-tape-pin 'token-seen k outs)))
    (and (fq468-clock (fq468-head-tape-edge-fsm-constraints) k envs outs)
         (equal (fq468-head-tape-pin 'append-seen k outs) 0)
         (equal (fq468-head-tape-pin 'commit-seen k outs) 1)
         (equal (fq468-head-tape-pin 'count-seen k outs) slot)
         (unsigned-byte-p 12 slot) (< slot 2049)
         (unsigned-byte-p 12 token) (< token 4019))))

(local (defthm fq468-tape-commit-and-replay-probes-see-the-same-array
  (let ((tape (fq468-tape-pin 'tape-seen k outs)))
    (and (equal (fq468-head-tape-pin 'tape-seen k outs) tape)
         (equal (fq468-head-tape-pin 'next-tape k outs) tape)
         (unsigned-byte-p 24588 (4vec->upper tape))
         (unsigned-byte-p 24588 (4vec->lower tape))
         (equal (4vec (4vec->upper tape) (4vec->lower tape)) tape)))
  :hints (("Goal"
           :in-theory (e/d (fq468-tape-pin fq468-head-tape-pin
                            (:e fq468-first-tape-edge-fsm-output-map)
                            (:e fq468-head-tape-edge-fsm-output-map)
                            lhs-eval-zx 4vec-concat 4vec-zero-ext)
                           (loghead))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-generated-commit-installs-the-physical-watched-word
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-shell-tape-generated-write-clock slot k envs outs)
             (equal (fq468-tape-watched-word slot (+ 2 k) outs)
                    (fq468-head-tape-pin 'token-seen k outs))))
  :hints (("Goal"
           :use ((:instance fq468-tape-commit-and-replay-probes-see-the-same-array
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-tape-commit-and-replay-probes-see-the-same-array
                   (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-native-tape-commit-installs-the-token-at-the-pre-edge-count
                   (base-cycle k) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-shell-tape-generated-write-clock fq468-tape-watched-word
                            fq468-tape-slot-bits fq468-clock fq468-outputs fq468-head-tape-pin)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p 4vec-part-select 4vec 4vec->upper 4vec->lower
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defund fq468-shell-tape-write-token (slot k envs outs)
  (let ((append-token (fq468-tape-pin 'token-seen k outs)))
    (cond ((and (fq468-tape-indexed-append-clock k envs outs)
                (equal (fq468-tape-pin 'count-seen k outs) slot)
                (< append-token 4019))
           append-token)
          ((fq468-shell-tape-generated-write-clock slot k envs outs)
           (fq468-head-tape-pin 'token-seen k outs))
          (t nil))))

(defthm fq468-g50-watched-tape-write-uses-the-accepted-token
  (let* ((outs (fq468-outputs envs initst))
         (written (fq468-shell-tape-write-token slot k envs outs)))
    (implies (and written (natp slot) (< slot 2049))
             (and (unsigned-byte-p 12 written) (< written 4019)
                  (equal (fq468-tape-watched-word slot (+ 2 k) outs) written))))
  :hints (("Goal"
           :use (fq468-g50-qualified-append-selects-one-watched-tape-word
                 fq468-g50-generated-commit-installs-the-physical-watched-word)
           :in-theory (e/d (fq468-shell-tape-write-token fq468-tape-indexed-append-clock
                            fq468-shell-tape-generated-write-clock unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-outputs fq468-tape-watched-word
                            fq468-tape-pin fq468-head-tape-pin fq468-clock))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-one-unselected-clock-preserves-the-watched-tape-word
  (let* ((outs (fq468-outputs envs initst))
         (word (fq468-tape-watched-word slot k outs)))
    (implies (and (natp k) (natp slot) (< slot 2049) (integerp word)
                  (fq468-tape-preserves-watched-clock slot k envs outs))
             (equal (fq468-tape-watched-word slot (+ 2 k) outs) word)))
  :hints (("Goal"
           :use ((:instance fq468-g50-other-tape-operations-preserve-the-indexed-watched-word (n 1)))
           :expand ((fq468-tape-watched-hold-window 1 slot k envs (fq468-outputs envs initst))
                    (fq468-tape-watched-hold-window 0 slot (+ 2 k) envs (fq468-outputs envs initst)))
           :in-theory (disable (tau-system) fq468-outputs fq468-tape-watched-word
                               fq468-tape-preserves-watched-clock)
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-shell-tape-slot-service-window (n slot k envs outs)
  (if (zp n)
      t
    (and (or (fq468-shell-tape-write-token slot k envs outs)
             (fq468-tape-preserves-watched-clock slot k envs outs))
         (fq468-shell-tape-slot-service-window (1- n) slot (+ 2 k) envs outs))))

(defun fq468-shell-tape-slot-after-writes (n slot k envs outs prior)
  (if (zp n)
      prior
    (fq468-shell-tape-slot-after-writes
     (1- n) slot (+ 2 k) envs outs
     (or (fq468-shell-tape-write-token slot k envs outs) prior))))

(defthm fq468-g50-ordered-appends-and-generated-commits-determine-the-watched-tape-word
  (let* ((outs (fq468-outputs envs initst))
         (word (fq468-shell-tape-slot-after-writes n slot k envs outs prior)))
    (implies (and (natp n) (natp k) (natp slot) (< slot 2049)
                  (implies (integerp prior)
                           (equal (fq468-tape-watched-word slot k outs) prior))
                  (fq468-shell-tape-slot-service-window n slot k envs outs)
                  (integerp word))
             (equal (fq468-tape-watched-word slot (+ k (* 2 n)) outs) word)))
  :hints (("Goal"
           :induct (fq468-shell-tape-slot-after-writes n slot k envs (fq468-outputs envs initst) prior)
           :in-theory (disable (tau-system) fq468-outputs fq468-tape-watched-word
                               fq468-shell-tape-write-token fq468-tape-preserves-watched-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-watched-tape-write-uses-the-accepted-token
                 fq468-g50-one-unselected-clock-preserves-the-watched-tape-word)
           :in-theory (enable unsigned-byte-p acl2::integer-range-p)
           :do-not-induct t))
  :rule-classes nil)
