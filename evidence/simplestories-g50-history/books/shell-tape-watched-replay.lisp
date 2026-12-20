(in-package "SV")

(include-book "first-tape-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-tape-indexed-append-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-tape-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-tape-watched-word (slot k outs)
  (fq468-tape-slot-bits slot (fq468-tape-pin 'tape-seen k outs)))

(defund fq468-tape-indexed-append-clock (k envs outs)
  (let ((count (fq468-tape-pin 'count-seen k outs)))
    (and (fq468-clock (fq468-first-tape-edge-fsm-constraints) k envs outs)
         (equal (fq468-tape-pin 'append-seen k outs) 1)
         (unsigned-byte-p 12 count) (< count 2048)
         (unsigned-byte-p 12 (fq468-tape-pin 'token-seen k outs)))))

(defund fq468-tape-indexed-replay-clock (slot k envs outs)
  (and (fq468-clock (fq468-first-tape-edge-fsm-constraints) k envs outs)
       (equal (fq468-tape-pin 'phase-seen k outs) 1)
       (equal (fq468-tape-pin 'position-seen k outs) slot)
       (unsigned-byte-p 12 slot) (< slot 2049)))

(local (defthm fq468-indexed-tape-rails-fill-the-physical-array
  (let ((tape (fq468-tape-pin 'tape-seen k outs)))
    (and (unsigned-byte-p 24588 (4vec->upper tape))
         (unsigned-byte-p 24588 (4vec->lower tape))
         (equal (4vec (4vec->upper tape) (4vec->lower tape)) tape)))
  :hints (("Goal" :in-theory (e/d (fq468-tape-pin lhs-eval-zx 4vec-concat 4vec-zero-ext)
                                  (loghead))))
  :rule-classes nil))

(local (defthm fq468-indexed-tape-sample-reconstructed-from-its-rails
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
               (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defthm fq468-g50-qualified-append-selects-one-watched-tape-word
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-tape-pin 'count-seen k outs))
         (prior (fq468-tape-watched-word slot k outs)))
    (implies (and (fq468-tape-indexed-append-clock k envs outs)
                  (natp slot) (< slot 2049)
                  (or (equal slot count) (integerp prior)))
             (equal (fq468-tape-watched-word slot (+ 2 k) outs)
                    (if (equal slot count) (fq468-tape-pin 'token-seen k outs) prior))))
  :hints (("Goal"
           :use ((:instance fq468-indexed-tape-rails-fill-the-physical-array
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-accepted-append-installs-the-word-at-the-actual-tape-count
                   (base-cycle k) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-accepted-append-preserves-every-other-defined-tape-word
                   (base-cycle k) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-tape-indexed-append-clock fq468-tape-watched-word fq468-tape-slot-bits
                            fq468-tape-pin fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p 4vec-part-select 4vec 4vec->upper 4vec->lower
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-qualified-replay-latches-the-indexed-watched-tape-word
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-tape-indexed-replay-clock slot k envs outs)
                  (integerp (fq468-tape-watched-word slot k outs)))
             (equal (fq468-tape-pin 'read-token (+ 2 k) outs)
                    (fq468-tape-watched-word slot k outs))))
  :hints (("Goal"
           :use ((:instance fq468-indexed-tape-rails-fill-the-physical-array
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-replay-loads-the-word-at-the-actual-tape-position
                   (base-cycle k) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-tape-indexed-replay-clock fq468-tape-watched-word fq468-tape-pin fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p fq468-tape-slot-bits 4vec-part-select 4vec 4vec->upper 4vec->lower
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-head-tape-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-head-tape-edge-fsm-output-map))) (nth k outs)))

(defund fq468-tape-preserves-watched-clock (slot k envs outs)
  (or (and (fq468-tape-indexed-append-clock k envs outs)
           (not (equal (fq468-tape-pin 'count-seen k outs) slot)))
      (let ((commit (fq468-head-tape-pin 'commit-seen k outs))
            (count (fq468-head-tape-pin 'count-seen k outs)))
        (and (fq468-clock (fq468-head-tape-edge-fsm-constraints) k envs outs)
             (equal (fq468-head-tape-pin 'append-seen k outs) 0)
             (or (equal commit 0)
                 (and (equal commit 1) (unsigned-byte-p 12 count) (< count 2049)
                      (not (equal count slot))
                      (unsigned-byte-p 12 (fq468-head-tape-pin 'token-seen k outs))))))))

(local (defthm fq468-g50-watched-tape-word-persists-across-an-unselected-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp slot) (< slot 2049) (integerp (fq468-tape-watched-word slot k outs))
                  (fq468-tape-preserves-watched-clock slot k envs outs))
             (equal (fq468-tape-watched-word slot (+ 2 k) outs)
                    (fq468-tape-watched-word slot k outs))))
  :hints (("Goal"
           :use (fq468-g50-qualified-append-selects-one-watched-tape-word
                 (:instance fq468-indexed-tape-rails-fill-the-physical-array (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-native-tape-holds-the-unselected-watched-word
                   (base-cycle k) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-native-tape-holds-the-watched-word-without-admission
                   (base-cycle k) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-tape-pin 'tape-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-tape-preserves-watched-clock fq468-outputs fq468-clock
                            fq468-tape-watched-word fq468-tape-pin fq468-head-tape-pin fq468-tape-slot-bits)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take 4vec-part-select 4vec 4vec->upper 4vec->lower unsigned-byte-p
                            fq468-tape-indexed-append-clock lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-tape-watched-hold-window (n slot k envs outs)
  (if (zp n)
      t
    (and (fq468-tape-preserves-watched-clock slot k envs outs)
         (fq468-tape-watched-hold-window (1- n) slot (+ 2 k) envs outs))))

(defthm fq468-g50-other-tape-operations-preserve-the-indexed-watched-word
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp n) (natp slot) (< slot 2049)
                  (integerp (fq468-tape-watched-word slot k outs))
                  (fq468-tape-watched-hold-window n slot k envs outs))
             (equal (fq468-tape-watched-word slot (+ k (* 2 n)) outs)
                    (fq468-tape-watched-word slot k outs))))
  :hints (("Goal" :induct (fq468-tape-watched-hold-window n slot k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-tape-watched-word fq468-tape-preserves-watched-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-watched-tape-word-persists-across-an-unselected-clock :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-replay-retrieves-its-accepted-append-over-other-slot-operations
  (let* ((outs (fq468-outputs envs initst))
         (after (+ 2 k))
         (replay (+ after (* 2 gap))))
    (implies (and (natp k) (natp gap) (natp slot) (< slot 2048)
                  (fq468-tape-indexed-append-clock k envs outs)
                  (equal (fq468-tape-pin 'count-seen k outs) slot)
                  (fq468-tape-watched-hold-window gap slot after envs outs)
                  (fq468-tape-indexed-replay-clock slot replay envs outs))
             (equal (fq468-tape-pin 'read-token (+ 2 replay) outs)
                    (fq468-tape-pin 'token-seen k outs))))
  :hints (("Goal"
           :use (fq468-g50-qualified-append-selects-one-watched-tape-word
                 (:instance fq468-g50-other-tape-operations-preserve-the-indexed-watched-word
                   (n gap) (k (+ 2 k)))
                 (:instance fq468-g50-qualified-replay-latches-the-indexed-watched-tape-word
                   (k (+ 2 k (* 2 gap)))))
           :in-theory (e/d (fq468-tape-indexed-append-clock unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-outputs fq468-clock fq468-tape-pin fq468-tape-watched-word
                            fq468-tape-indexed-replay-clock fq468-tape-watched-hold-window))
           :do-not-induct t))
  :rule-classes nil)
