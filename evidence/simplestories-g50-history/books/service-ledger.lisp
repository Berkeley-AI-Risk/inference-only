(in-package "SV")

(include-book "service-transcript" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq684-time (reset n) (+ 2 reset (* 2 n)))

(defund fq684-tape (reset n outs)
  (fq684-ram-run n (+ 2 reset) outs nil))

(defund fq684-active (k outs)
  (fq684-live (fq676-pin 'phase-seen k outs)))

(defund fq684-hold (k outs)
  (equal (fq676-pin 'phase-seen k outs) 22))

(defund fq684-progress (k outs)
  (fq684-frontier (fq676-pin 'phase-seen k outs) (fq676-pin 'committed-seen k outs)))

(defund fq684-action (k outs)
  (cond ((equal (fq676-pin 'step-take k outs) 1) :step)
        ((equal (fq676-pin 'phase-seen k outs) 1) :read)
        ((equal (fq468-head-tape-pin 'commit-seen k outs) 1) :publish)
        (t nil)))

(defund fq684-address (k outs)
  (if (equal (fq676-pin 'phase-seen k outs) 1)
      (fq676-pin 'position-seen k outs)
    (fq676-pin 'committed-seen k outs)))

(defund fq684-data (k outs)
  (if (equal (fq676-pin 'phase-seen k outs) 1)
      (fq468-tape-pin 'read-token (+ 2 k) outs)
    (fq676-pin 'winner-seen k outs)))

; This is a log of physical events, not a prescribed service schedule.
(defun fq684-transcript (reset n outs)
  (if (zp n)
      nil
    (let* ((i (1- n)) (k (fq684-time reset i)))
      (fq684-observe i (fq684-tape reset i outs) (fq684-action k outs)
                     (fq684-address k outs) (fq684-data k outs)
                     (fq684-transcript reset i outs)))))

(defund fq684-opened (reset n rec outs)
  (let* ((i (nth 0 rec)) (k (fq684-time reset i)))
    (and (natp i) (< i n)
         (equal (fq676-pin 'step-take k outs) 1)
         (equal (fq676-pin 'phase-seen k outs) 0)
         (equal (fq676-pin 'phase-seen (+ 2 k) outs) 1)
         (equal (nth 1 rec) (fq676-pin 'committed-seen k outs))
         (equal (nth 2 rec) (fq684-tape reset i outs)))))

(defund fq684-tracked (reset n k outs)
  (let ((rec (fq684-transcript reset n outs)))
    (and (fq684-cursor-at k outs)
         (implies (fq684-active k outs)
                  (and (fq684-opened reset n rec outs)
                       (fq684-accounts rec (fq684-tape reset n outs)
                                       (fq684-progress k outs) (fq684-hold k outs)))))))

(local
 (defthm fq684-run-list
   (implies (true-listp tape) (true-listp (fq684-ram-run n k outs tape)))
   :hints (("Goal" :induct (fq684-ram-run n k outs tape)
            :in-theory (enable fq684-ram-next)))
   :rule-classes nil))

(defthm fq684-tape-is-list
  (true-listp (fq684-tape reset n outs))
  :hints (("Goal" :in-theory (enable fq684-tape)
           :use ((:instance fq684-run-list (k (+ 2 reset)) (tape nil)))))
  :rule-classes :type-prescription)

(defthm fq684-surviving-clock
  (implies (and (fq684-flow-at k outs) (fq684-active (+ 2 k) outs))
           (and (equal (fq676-pin 'reset-low-seen k outs) 1)
                (equal (fq676-pin 'reset-rise-seen (+ 1 k) outs) 1)
                (equal (fq676-pin 'reset-after-seen (+ 2 k) outs) 1)
                (equal (fq676-pin 'clear-low-seen k outs) 0)
                (if (equal (fq676-pin 'step-take k outs) 1)
                    (and (equal (fq676-pin 'phase-seen k outs) 0)
                         (equal (fq676-pin 'phase-seen (+ 2 k) outs) 1))
                  (fq684-active k outs))))
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory)
                                       '(fq684-flow-at fq684-flow fq684-active))))
  :rule-classes nil)

(defthm fq684-g50-transfer-requires-no-latched-failure
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq676-reached-p k outs) (fq676-clock-p k envs outs)
                  (equal (fq676-pin 'step-take k outs) 1))
             (equal (fq676-pin 'fail-seen k outs) 0)))
  :hints (("Goal"
           :use ((:instance fq676-g50-actual-step-transfer-decode (base-cycle k)))
           :in-theory (e/d (fq676-reached-p fq676-shell-invariant fq676-clock-p
                            fq676-contacts-defined-p fq676-pin fq468-clock fq468-outputs
                            (:e fq676-step-ports-fsm-output-map) (:e fq676-step-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-reachable-counter-domains
   (implies (fq676-reached-p k outs)
            (and (natp (fq676-pin 'phase-seen k outs))
                 (natp (fq676-pin 'tape-seen k outs))
                 (natp (fq676-pin 'committed-seen k outs))))
   :hints (("Goal" :in-theory (enable fq676-reached-p fq676-shell-invariant
                                       unsigned-byte-p acl2::integer-range-p)))
   :rule-classes nil))

; A raw generated write can be invisible on an aborted clock. If work
; survives, it occurs exactly on the transition into token hold.
(local
 (defthm fq684-surviving-commit-origin
   (implies (and (fq684-ram-port-equations-p k outs)
                 (equal (fq468-head-tape-pin 'commit-seen k outs) 1))
            (and (equal (fq676-pin 'phase-seen k outs) 21)
                 (equal (fq676-pin 'complete-seen k outs) 1)
                 (< (fq676-pin 'winner-seen k outs) 4019)))
   :hints (("Goal" :in-theory (enable fq684-ram-port-equations-p fq684-ram-ports)
            :do-not-induct t))
   :rule-classes nil))

(defund fq684-account-at (k outs tape next)
  (fq684-account-edge (fq684-active k outs) (fq684-hold k outs)
                      (fq684-progress k outs) tape (fq684-action k outs)
                      (fq684-address k outs) (fq684-data k outs)
                      (fq684-hold (+ 2 k) outs) (fq684-progress (+ 2 k) outs) next))

(local
 (defthm fq684-frontier-one
   (implies (natp c) (equal (fq684-frontier 1 c) c))
   :hints (("Goal" :in-theory (enable fq684-frontier)))))

(local
 (defthm fq684-frontier-end
   (implies (and (or (equal phase 21) (equal phase 22)) (natp c))
            (equal (fq684-frontier phase c) c))
   :hints (("Goal" :in-theory (enable fq684-frontier)))))

(local
 (defthm fq684-publish-length
   (implies (fq684-cursor phase fail tape committed position)
            (implies (equal phase 21) (equal committed tape)))
   :hints (("Goal" :in-theory (enable fq684-cursor)))
   :rule-classes nil))

(local
 (defthm fq684-no-change
   (implies (and (natp a) (natp b)
                 (equal (equal p 22) (equal q 22))
                 (equal (fq684-original-length p a) (fq684-original-length q b)))
            (equal a b))
   :hints (("Goal" :in-theory (enable fq684-original-length)))
   :rule-classes nil))

(defthm fq684-g50-surviving-event
  (let* ((outs (fq468-outputs envs initst))
         (tape (fq684-tape reset n outs))
         (next (fq684-tape reset (+ 1 n) outs)))
    (implies (and (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-ram-clock-p k envs outs)
                  (fq684-cursor-at k outs)
                  (fq684-active (+ 2 k) outs))
             (and (fq684-account-at k outs tape next)
                  (implies (equal (fq684-action k outs) :publish)
                           (< (fq676-pin 'winner-seen k outs) 4019)))))
  :hints (("Goal"
           :cases ((equal (fq676-pin 'step-take k (fq468-outputs envs initst)) 1)
                   (equal (fq676-pin 'phase-seen k (fq468-outputs envs initst)) 1)
                   (equal (fq676-pin 'phase-seen k (fq468-outputs envs initst)) 22)
                   (equal (fq676-pin 'phase-seen (+ 2 k) (fq468-outputs envs initst)) 22))
           :use ((:instance fq684-publish-length
                    (phase (fq676-pin 'phase-seen k (fq468-outputs envs initst)))
                    (tape (fq676-pin 'tape-seen k (fq468-outputs envs initst)))
                    (committed (fq676-pin 'committed-seen k (fq468-outputs envs initst)))
                    (position (fq676-pin 'position-seen k (fq468-outputs envs initst)))
                    (fail (fq676-pin 'fail-seen k (fq468-outputs envs initst))))
                 (:instance fq684-no-change
                    (p (fq676-pin 'phase-seen k (fq468-outputs envs initst)))
                    (q (fq676-pin 'phase-seen (+ 2 k) (fq468-outputs envs initst)))
                    (a (fq676-pin 'tape-seen k (fq468-outputs envs initst)))
                    (b (fq676-pin 'tape-seen (+ 2 k) (fq468-outputs envs initst))))
                 fq684-g50-one-clock-tracks-the-replay-frontier
                 fq684-ram-g50-actual-write-enables-and-count
                 (:instance fq684-surviving-commit-origin (outs (fq468-outputs envs initst)))
                 (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                            (end k) (slot 0))
                 (:instance fq684-reachable-counter-domains (outs (fq468-outputs envs initst)))
                 fq684-ram-g50-run-advance
                 (:instance fq684-tape-is-list (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq684-active fq684-hold fq684-progress fq684-ram-clock-p
                             fq684-flow-at fq684-flow fq684-cursor-at
                             fq684-action
                             fq684-address fq684-data fq684-account-at fq684-account-edge
                             fq684-tape (:e fq684-live))
                            ((tau-system) fq468-outputs fq684-ram-run nth binary-append))
           :do-not-induct t))
  :rule-classes nil)
