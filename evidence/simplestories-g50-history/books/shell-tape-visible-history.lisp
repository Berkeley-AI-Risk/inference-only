(in-package "SV")

(include-book "shell-tape-count-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-tape-last-write-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-prefix-fault-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-shell-tape-count-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-shell-tape-count-ports-fsm-output-map))) (nth k outs)))

(defund fq468-shell-live-tape-clock (k envs outs)
  (and (fq468-clock (fq468-shell-tape-count-ports-fsm-constraints) k envs outs)
       (fq468-clock (fq468-first-tape-edge-fsm-constraints) k envs outs)
       (fq468-clock (fq468-head-tape-edge-fsm-constraints) k envs outs)
       (fq468-clock (fq468-shell-prefix-admission-ports-fsm-constraints) k envs outs)
       (equal (fq468-shell-tape-count-pin 'reset-low-seen k outs) 1)
       (equal (fq468-shell-tape-count-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-shell-tape-count-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-shell-tape-count-pin 'clear-low-seen k outs) 0)
       (equal (fq468-shell-tape-count-pin 'clear-rise-seen (+ 1 k) outs) 0)
       (unsigned-byte-p 5 (fq468-shell-tape-count-pin 'phase-seen k outs))
       (unsigned-byte-p 12 (fq468-shell-tape-count-pin 'count-seen k outs))
       (unsigned-byte-p 12 (fq468-shell-tape-count-pin 'append-token-seen k outs))
       (unsigned-byte-p 12 (fq468-shell-tape-count-pin 'winner-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'owner-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'fail-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'locked-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'upstream-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'child-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'lock-fault-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'watchdog-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'public-fault-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'private-fault-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'matching-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'append-valid-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'step-valid-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'extra-row-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'complete-seen k outs))))

(local (defthm fq468-live-tape-count-and-write-probes-observe-the-same-array
  (let ((count (fq468-tape-pin 'count-seen k outs))
        (append (fq468-tape-pin 'append-seen k outs)))
    (and (equal (fq468-shell-tape-count-pin 'count-seen k outs) count)
         (equal (fq468-shell-tape-count-pin 'next-count k outs) count)
         (equal (fq468-head-tape-pin 'count-seen k outs) count)
         (equal (fq468-shell-tape-count-pin 'append k outs) append)
         (equal (fq468-head-tape-pin 'append-seen k outs) append)
         (equal (fq468-shell-tape-count-pin 'append-token-seen k outs) (fq468-tape-pin 'token-seen k outs))
         (equal (fq468-shell-tape-count-pin 'generated k outs) (fq468-head-tape-pin 'commit-seen k outs))
         (equal (fq468-shell-tape-count-pin 'winner-seen k outs) (fq468-head-tape-pin 'token-seen k outs))))
  :hints (("Goal"
           :in-theory (e/d (fq468-shell-tape-count-pin fq468-tape-pin fq468-head-tape-pin
                            (:e fq468-shell-tape-count-ports-fsm-output-map)
                            (:e fq468-first-tape-edge-fsm-output-map)
                            (:e fq468-head-tape-edge-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-live-tape-clock-qualifies-the-observed-count-and-write
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-tape-pin 'count-seen k outs))
         (after (fq468-tape-pin 'count-seen (+ 2 k) outs))
         (append (fq468-tape-pin 'append-seen k outs))
         (generated (fq468-head-tape-pin 'commit-seen k outs))
         (failed (fq468-shell-tape-count-pin 'fail-seen (+ 2 k) outs)))
    (implies (fq468-shell-live-tape-clock k envs outs)
             (and (unsigned-byte-p 12 count)
                  (unsigned-byte-p 1 append) (unsigned-byte-p 1 generated)
                  (unsigned-byte-p 12 (fq468-tape-pin 'token-seen k outs))
                  (unsigned-byte-p 12 (fq468-head-tape-pin 'token-seen k outs))
                  (implies (equal (fq468-shell-tape-count-pin 'fail-seen k outs) 1)
                           (equal failed 1))
                  (or (equal after count)
                      (and (< count 2049) (equal after (+ 1 count))
                           (or (equal append 1) (equal generated 1))))
                  (implies (and (equal failed 0) (equal append 1))
                           (< (fq468-tape-pin 'token-seen k outs) 4019))
                  (implies (equal append 1) (and (< count 2048) (equal generated 0)))
                  (implies (equal generated 1)
                           (and (< count 2049) (< (fq468-head-tape-pin 'token-seen k outs) 4019))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-live-tape-count-grows-only-with-a-physical-write
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-live-tape-count-and-write-probes-observe-the-same-array
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-live-tape-count-and-write-probes-observe-the-same-array
                   (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-conflicting-or-out-of-vocabulary-public-command-latches-shell-fault
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-latched-shell-fault-stays-closed-through-clear-and-commands
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-shell-live-tape-clock fq468-shell-tape-count-pin fq468-clock fq468-outputs
                            (:executable-counterpart fq468-shell-tape-count-ports-fsm-output-map))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-live-tape-clock-preserves-or-installs-each-visible-slot
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-tape-pin 'count-seen k outs))
         (after (fq468-tape-pin 'count-seen (+ 2 k) outs)))
    (implies (and (fq468-shell-live-tape-clock k envs outs)
                  (equal (fq468-shell-tape-count-pin 'fail-seen (+ 2 k) outs) 0)
                  (natp slot) (< slot 2049) (< slot after))
             (if (< slot count)
                 (fq468-tape-preserves-watched-clock slot k envs outs)
               (fq468-shell-tape-write-token slot k envs outs))))
  :hints (("Goal"
           :use (fq468-g50-live-tape-clock-qualifies-the-observed-count-and-write
                 (:instance fq468-live-tape-count-and-write-probes-observe-the-same-array
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-shell-live-tape-clock fq468-tape-preserves-watched-clock
                            fq468-shell-tape-write-token fq468-tape-indexed-append-clock
                            fq468-shell-tape-generated-write-clock unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-outputs fq468-shell-tape-count-pin fq468-tape-pin
                            fq468-head-tape-pin fq468-clock))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-shell-healthy-live-tape-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-shell-live-tape-clock k envs outs)
         (equal (fq468-shell-tape-count-pin 'fail-seen (+ 2 k) outs) 0)
         (fq468-shell-healthy-live-tape-window (1- n) (+ 2 k) envs outs))))

(defun fq468-shell-live-tape-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-shell-live-tape-clock k envs outs)
         (fq468-shell-live-tape-window (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-live-tape-clock-defines-the-retained-fault-bit
  (implies (fq468-shell-live-tape-clock k envs outs)
           (unsigned-byte-p 1 (fq468-shell-tape-count-pin 'fail-seen k outs)))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory) '(fq468-shell-live-tape-clock))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-live-tape-history-retains-a-latched-fault
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp n)
                  (fq468-shell-live-tape-window n k envs outs)
                  (equal (fq468-shell-tape-count-pin 'fail-seen k outs) 1))
             (equal (fq468-shell-tape-count-pin 'fail-seen (+ k (* 2 n)) outs) 1)))
  :hints (("Goal"
           :induct (fq468-shell-live-tape-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-tape-count-pin fq468-shell-live-tape-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-live-tape-clock-qualifies-the-observed-count-and-write
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-healthy-live-tape-sample-has-no-earlier-fault-in-its-epoch
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp n)
                  (fq468-shell-live-tape-window n k envs outs)
                  (equal (fq468-shell-tape-count-pin 'fail-seen (+ k (* 2 n)) outs) 0))
             (fq468-shell-healthy-live-tape-window n k envs outs)))
  :hints (("Goal"
           :induct (fq468-shell-live-tape-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-tape-count-pin fq468-shell-live-tape-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-live-tape-clock-defines-the-retained-fault-bit
                   (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-live-tape-history-retains-a-latched-fault
                   (k (+ 2 k)) (n (1- n))))
           :in-theory (enable unsigned-byte-p acl2::integer-range-p)
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-shell-visible-tape-model-word (n slot k envs outs prior)
  (if (zp n)
      prior
    (let* ((after (+ 2 k))
           (newly-visible (and (< slot (fq468-tape-pin 'count-seen after outs))
                               (not (< slot (fq468-tape-pin 'count-seen k outs)))))
           (word (if newly-visible (fq468-shell-tape-write-token slot k envs outs) prior)))
      (fq468-shell-visible-tape-model-word (1- n) slot after envs outs word))))

(defthm fq468-g50-live-tape-prefix-contains-only-words-installed-in-its-epoch
  (let* ((outs (fq468-outputs envs initst))
         (after (+ k (* 2 n)))
         (model (fq468-shell-visible-tape-model-word n slot k envs outs prior))
         (word (fq468-tape-watched-word slot after outs)))
    (implies (and (natp k) (natp n) (natp slot) (< slot 2049)
                  (implies (< slot (fq468-tape-pin 'count-seen k outs))
                           (and (unsigned-byte-p 12 prior) (< prior 4019)
                                (equal (fq468-tape-watched-word slot k outs) prior)))
                  (fq468-shell-healthy-live-tape-window n k envs outs)
                  (< slot (fq468-tape-pin 'count-seen after outs)))
             (and (equal word model) (unsigned-byte-p 12 model) (< model 4019))))
  :hints (("Goal"
           :induct (fq468-shell-visible-tape-model-word n slot k envs (fq468-outputs envs initst) prior)
           :in-theory (disable (tau-system) fq468-outputs fq468-tape-pin fq468-tape-watched-word
                               fq468-shell-live-tape-clock fq468-shell-tape-count-pin
                               fq468-tape-preserves-watched-clock
                               fq468-shell-tape-write-token unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-live-tape-clock-preserves-or-installs-each-visible-slot
                 fq468-g50-one-unselected-clock-preserves-the-watched-tape-word
                 fq468-g50-watched-tape-write-uses-the-accepted-token)
           :in-theory (enable unsigned-byte-p acl2::integer-range-p)
           :do-not-induct t))
  :rule-classes nil)
