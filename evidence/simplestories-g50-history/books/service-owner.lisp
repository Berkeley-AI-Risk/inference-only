(in-package "SV")

(include-book "service-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "service-winner-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Log *every* accepted physical argmax result after the last STEP.
; The theorem below shows that the list is a singleton at token hold.
(defund fq684-notice (k outs prior)
  (cond ((equal (fq676-pin 'step-take k outs) 1) nil)
        ((equal (fq684-win-pin 'xfer k outs) 1)
         (cons (fq684-win-pin 'offer k outs) prior))
        (t prior)))

(defun fq684-winners (reset n outs)
  (if (zp n) nil
    (fq684-notice (fq684-time reset (1- n)) outs
                  (fq684-winners reset (1- n) outs))))

; In phases before head terminals, a saved winner cannot belong to
; the current computation. At the terminals a winner may be latched
; before completion. Publication retires the same token.
(defund fq684-winner-invariant (phase seen held generated winners writes)
  (implies (fq684-live phase)
           (if (equal phase 22)
               (and (equal winners (list generated))
                    (equal writes winners)
                    (< generated 4019))
             (and (equal writes nil)
                  (if (equal phase 21)
                      (equal winners (if (equal seen 1) (list held) nil))
                    (and (equal seen 0) (equal winners nil)))))))

(defund fq684-bound (k outs winners rec)
  (fq684-winner-invariant (fq676-pin 'phase-seen k outs)
                          (fq684-win-pin 'seen k outs) (fq684-win-pin 'held k outs)
                          (fq684-win-pin 'generated k outs) winners (nth 5 rec)))

; The winner log and the write log are computed independently. Neither
; tests the desired equality, even when a new fault aborts the command.
(defund fq684-winner-at (reset n outs)
  (fq684-bound (fq684-time reset n) outs
               (fq684-winners reset n outs) (fq684-transcript reset n outs)))

(defun fq684-win-history (reset n envs outs)
  (if (zp n) t
    (and (fq684-win-clock-p (fq684-time reset (1- n)) envs outs)
         (fq684-win-history reset (1- n) envs outs))))

(local
 (defthm fq684-write-log-update
   (equal (nth 5 (fq684-observe n tape action address data rec))
          (cond ((eq action :step) nil)
                ((eq action :publish) (append (nth 5 rec) (list data)))
                (t (nth 5 rec))))
   :hints (("Goal" :in-theory (enable fq684-observe nth)))))

(local
 (defthm fq684-live-survives-healthy
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq676-reached-p k outs) (fq684-cursor-at k outs)
                   (fq684-win-clock-p k envs outs) (fq684-flow-at k outs)
                   (fq684-active (+ 2 k) outs))
              (and (equal (fq676-pin 'reset-low-seen k outs) 1)
                   (equal (fq676-pin 'reset-rise-seen (+ 1 k) outs) 1)
                   (equal (fq676-pin 'reset-after-seen (+ 2 k) outs) 1)
                   (equal (fq676-pin 'clear-low-seen k outs) 0)
                   (equal (fq676-pin 'fail-seen k outs) 0))))
   :hints (("Goal"
            :use ((:instance fq684-surviving-clock (outs (fq468-outputs envs initst)))
                  fq684-g50-transfer-requires-no-latched-failure)
            :in-theory (union-theories (theory 'minimal-theory)
                        '(fq684-win-clock-p fq684-active fq684-cursor-at fq684-cursor))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-observed-step-or-write
   (let ((action (fq684-action k outs)) (p (fq676-pin 'phase-seen k outs)))
     (implies (fq684-account-at k outs tape next)
              (and (iff (equal action :step) (equal (fq676-pin 'step-take k outs) 1))
                   (iff (equal action :publish)
                        (and (not (equal p 22)) (fq684-hold (+ 2 k) outs)))
                   (implies (equal action :publish)
                            (equal (fq684-data k outs) (fq676-pin 'winner-seen k outs))))))
   :hints (("Goal" :in-theory (e/d (fq684-account-at fq684-account-edge fq684-hold
                                    fq684-data fq684-action)
                                   ((tau-system) nth binary-append))))
   :rule-classes nil))

(local
 (defthm fq684-winner-phase-cases
   (let ((p (fq676-pin 'phase-seen k outs))
         (q (fq676-pin 'phase-seen (+ 2 k) outs)))
     (implies (and (fq676-reached-p k outs)
                   (fq684-flow-at k outs) (fq684-active (+ 2 k) outs))
              (and (fq684-live q)
                   (if (equal (fq676-pin 'step-take k outs) 1)
                       (and (equal p 0) (equal q 1))
                     (and (fq684-live p)
                          (cond ((equal p 22) (equal q 22))
                                ((equal p 21) (or (equal q 21) (equal q 22)))
                                (t (and (<= 1 p) (<= p 20) (not (equal q 22))))))))))
   :hints (("Goal"
            :in-theory (e/d (fq684-flow-at fq684-flow fq684-active
                             fq676-reached-p fq676-shell-invariant
                             unsigned-byte-p acl2::integer-range-p fq684-live)
                            ((tau-system)))
            :do-not-induct t))
   :rule-classes nil))


; Split before unfolding the winner invariant. A winner can only be
; accepted in phase 21, either one or more clocks before completion, or
; on completion itself. A held token is stable during backpressure.
(local
 (defthm fq684-winner-preservation
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq676-reached-p k outs) (fq684-cursor-at k outs)
                   (fq684-win-clock-p k envs outs) (fq684-flow-at k outs)
                   (fq684-active (+ 2 k) outs)
                   (fq684-account-at k outs tape next)
                   (fq684-bound k outs winners rec))
              (fq684-bound (+ 2 k) outs
                           (fq684-notice k outs winners)
                           (fq684-observe n tape (fq684-action k outs) (fq684-address k outs)
                                          (fq684-data k outs) rec))))
   :hints (("Goal"
            :cases ((equal (fq676-pin 'step-take k (fq468-outputs envs initst)) 1)
                    (equal (fq676-pin 'phase-seen k (fq468-outputs envs initst)) 22)
                    (equal (fq676-pin 'phase-seen (+ 2 k) (fq468-outputs envs initst)) 22)
                    (equal (fq676-pin 'phase-seen k (fq468-outputs envs initst)) 21))
            :use (fq684-live-survives-healthy fq684-win-g50-one-edge
                  (:instance fq684-observed-step-or-write (outs (fq468-outputs envs initst)))
                  (:instance fq684-winner-phase-cases (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq684-bound fq684-winner-invariant fq684-notice fq684-hold
                             (:e fq684-live))
                            ((tau-system) fq468-outputs nth))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-winners-step
  (implies (natp n)
           (equal (fq684-winners reset (+ 1 n) outs)
                  (fq684-notice (fq684-time reset n) outs (fq684-winners reset n outs))))
  :hints (("Goal" :expand (fq684-winners reset (+ 1 n) outs)))
  :rule-classes nil)


(defthm fq684-g50-winner-step
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-ram-clock-p k envs outs) (fq684-win-clock-p k envs outs)
                  (fq684-winner-at reset n outs))
             (fq684-winner-at reset (+ 1 n) outs)))
  :hints (("Goal"
           :use (fq684-g50-transcript-through-every-prefix
                 (:instance fq684-g50-surviving-event (k (fq684-time reset n)))
                 (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                            (end (fq684-time reset n)) (slot 0))
                 (:instance fq684-g50-one-clock-tracks-the-replay-frontier
                            (k (fq684-time reset n)))
                 (:instance fq684-transcript-step (outs (fq468-outputs envs initst)))
                 (:instance fq684-winners-step (outs (fq468-outputs envs initst)))
                 (:instance fq684-winner-preservation
                   (k (fq684-time reset n))
                   (tape (fq684-tape reset n (fq468-outputs envs initst)))
                   (next (fq684-tape reset (+ 1 n) (fq468-outputs envs initst)))
                   (rec (fq684-transcript reset n (fq468-outputs envs initst)))
                   (winners (fq684-winners reset n (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                       '((:e natp) fq684-win-clock-p fq684-tracked fq684-winner-at
                         fq684-bound fq684-winner-invariant fq684-active fq684-time-next))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-g50-winner-history
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-win-history reset n envs outs))
             (fq684-winner-at reset n outs)))
  :hints (("Goal" :induct (fq684-clock-induct n)
           :in-theory (disable (tau-system) fq468-outputs)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq684-qualified-shorter-prefix (outs (fq468-outputs envs initst)))
                 (:instance fq684-g50-winner-step (n (1- n))))
           :expand (fq684-win-history reset n envs (fq468-outputs envs initst))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use ((:instance fq684-g50-reset-starts-idle (k reset)))
           :in-theory (e/d (fq684-winner-at fq684-bound fq684-winner-invariant
                            fq684-ram-from-reset-p (:e fq684-live))
                           ((tau-system) fq468-outputs fq684-winners fq684-transcript))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-g50-held-token-is-its-own-unique-winner
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n))
         (token (fq684-win-pin 'generated k outs))
         (rec (fq684-transcript reset n outs)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-win-history reset n envs outs)
                  (equal (fq676-pin 'phase-seen k outs) 22))
             (and (< token 4019)
                  (equal (fq684-winners reset n outs) (list token))
                  (equal (nth 5 rec) (list token))
                  (equal (fq684-tape reset n outs) (append (nth 2 rec) (list token))))))
  :hints (("Goal"
           :use (fq684-g50-winner-history
                 fq684-g50-every-held-token-has-the-exact-replayed-suffix)
           :in-theory (e/d (fq684-winner-at fq684-bound fq684-winner-invariant (:e fq684-live))
                           ((tau-system) fq468-outputs fq684-winners fq684-transcript nth
                            binary-append))
           :do-not-induct t))
  :rule-classes nil)
