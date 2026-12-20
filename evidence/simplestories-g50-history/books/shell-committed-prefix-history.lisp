(in-package "SV")

(include-book "shell-committed-prefix-clock-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-prefix-step-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-shell-commit-count-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-terminal-layer-five-shell-ports-fsm-output-map))) (nth k outs)))

(defund fq468-shell-position-commit-p (k outs)
  (and (equal (fq468-shell-commit-count-pin 'phase-seen k outs) 10)
       (equal (fq468-shell-commit-count-pin 'busy-seen k outs) 0)
       (equal (fq468-shell-commit-count-pin 'prefixes-seen k outs) 1)))

(defund fq468-shell-committed-prefix-live-clock (k envs outs)
  (and (fq468-clock (fq468-terminal-layer-five-shell-ports-fsm-constraints) k envs outs)
       (equal (fq468-shell-commit-count-pin 'reset-low-seen k outs) 1)
       (equal (fq468-shell-commit-count-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-shell-commit-count-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-shell-commit-count-pin 'clear-seen k outs) 0)
       (equal (fq468-shell-commit-count-pin 'clear-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-shell-commit-count-pin 'locked-seen k outs) 1)
       (equal (fq468-shell-commit-count-pin 'upstream-seen k outs) 0)
       (equal (fq468-shell-commit-count-pin 'child-seen k outs) 0)
       (equal (fq468-shell-commit-count-pin 'lock-fault-seen k outs) 0)
       (equal (fq468-shell-commit-count-pin 'watchdog-seen k outs) 0)
       (equal (fq468-shell-commit-count-pin 'public-fault-seen k outs) 0)
       (equal (fq468-shell-commit-count-pin 'private-fault-seen k outs) 0)
       (equal (fq468-shell-commit-count-pin 'fail-seen k outs) 0)
       (unsigned-byte-p 5 (fq468-shell-commit-count-pin 'phase-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-commit-count-pin 'busy-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-commit-count-pin 'prefixes-seen k outs))
       (unsigned-byte-p 12 (fq468-shell-commit-count-pin 'position-seen k outs))
       (implies (fq468-shell-position-commit-p k outs)
                (unsigned-byte-p 11 (fq468-shell-commit-count-pin 'position-seen k outs)))
       (unsigned-byte-p 12 (fq468-shell-commit-count-pin 'tape-seen k outs))
       (unsigned-byte-p 12 (fq468-shell-commit-count-pin 'committed-seen k outs))))

(defund fq468-shell-committed-prefix-clock (k envs outs)
  (and (fq468-shell-committed-prefix-live-clock k envs outs)
       (implies (fq468-shell-position-commit-p k outs)
                (equal (fq468-shell-commit-count-pin 'position-seen k outs)
                       (fq468-shell-commit-count-pin 'committed-seen k outs)))))

(local
 (defthm fq468-shell-admission-and-terminal-views-share-the-physical-committed-count
   (and (equal (fq468-shell-commit-count-pin 'committed-seen k outs)
               (fq468-shell-prefix-pin 'committed-seen k outs))
        (equal (fq468-shell-commit-count-pin 'next-committed k outs)
               (fq468-shell-prefix-pin 'committed-seen k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-shell-commit-count-pin fq468-shell-prefix-pin
                             (:e fq468-terminal-layer-five-shell-ports-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-shell-committing-a-legal-position-does-not-overflow-the-count
   (implies (unsigned-byte-p 11 position)
            (equal (loghead 12 (+ 1 position)) (+ 1 position)))
   :hints (("Goal"
            :use ((:instance acl2::loghead-identity (size 12) (i (+ 1 position))))
            :in-theory (e/d (unsigned-byte-p integer-range-p) (acl2::loghead-identity loghead))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-a-qualified-shell-clock-counts-only-an-owned-position-commit
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-shell-committed-prefix-clock k envs outs)
             (equal (fq468-shell-prefix-pin 'committed-seen (+ 2 k) outs)
                    (+ (fq468-shell-prefix-pin 'committed-seen k outs)
                       (if (fq468-shell-position-commit-p k outs) 1 0)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-healthy-shell-updates-the-committed-prefix-only-at-the-layer-five-commit
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-shell-admission-and-terminal-views-share-the-physical-committed-count
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-shell-admission-and-terminal-views-share-the-physical-committed-count
                   (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-shell-committing-a-legal-position-does-not-overflow-the-count
                   (position (fq468-shell-commit-count-pin 'position-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-shell-committed-prefix-clock fq468-shell-committed-prefix-live-clock
                            fq468-shell-position-commit-p
                            fq468-shell-commit-count-pin fq468-clock fq468-outputs unsigned-byte-p
                            (:e fq468-terminal-layer-five-shell-ports-fsm-output-map)
                            (:e fq468-terminal-layer-five-shell-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take fq468-shell-prefix-pin loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-shell-committed-prefix-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-shell-committed-prefix-clock k envs outs)
         (fq468-shell-committed-prefix-window (1- n) (+ 2 k) envs outs))))

(defun fq468-shell-committed-prefix-live-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-shell-committed-prefix-live-clock k envs outs)
         (fq468-shell-committed-prefix-live-window (1- n) (+ 2 k) envs outs))))

(defun fq468-shell-position-commits (n k outs)
  (if (zp n)
      0
    (+ (if (fq468-shell-position-commit-p k outs) 1 0)
       (fq468-shell-position-commits (1- n) (+ 2 k) outs))))

(defthm fq468-g50-qualified-shell-history-advances-the-prefix-by-the-actual-commits
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp n) (natp (fq468-shell-prefix-pin 'committed-seen k outs))
                  (fq468-shell-committed-prefix-window n k envs outs))
             (equal (fq468-shell-prefix-pin 'committed-seen (+ k (* 2 n)) outs)
                    (+ (fq468-shell-prefix-pin 'committed-seen k outs)
                       (fq468-shell-position-commits n k outs)))))
  :hints (("Goal"
           :induct (fq468-shell-position-commits n k (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-committed-prefix-clock
                               fq468-shell-position-commit-p fq468-shell-prefix-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-a-qualified-shell-clock-counts-only-an-owned-position-commit
           :do-not-induct t))
  :rule-classes nil)
