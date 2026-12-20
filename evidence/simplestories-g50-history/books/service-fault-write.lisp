(in-package "SV")

(include-book "service-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; An edge can finish the head and advance the count, then enter FAIL.
; Check ownership at the source terminals, without assuming token hold
; at the destination. Exclude invisible writes during reset or CLEAR.
(defund fq684-publication (k outs)
  (and (equal (fq468-head-tape-pin 'commit-seen k outs) 1)
       (not (fq684-ram-erase-p k outs))
       (fq684-ram-extend-p k outs)))

(local
 (defthm fq684-publication-inputs
   (implies (and (fq684-ram-port-equations-p k outs)
                 (fq684-ram-clock-p k envs outs)
                 (fq684-publication k outs))
            (and (equal (fq676-pin 'phase-seen k outs) 21)
                 (equal (fq676-pin 'reset-low-seen k outs) 1)
                 (equal (fq676-pin 'reset-rise-seen (+ 1 k) outs) 1)
                 (equal (fq676-pin 'reset-after-seen (+ 2 k) outs) 1)
                 (equal (fq676-pin 'clear-low-seen k outs) 0)
                 (equal (fq676-pin 'fail-seen k outs) 0)
                 (equal (fq676-pin 'extra-row-seen k outs) 0)
                 (equal (fq676-pin 'complete-seen k outs) 1)
                 (equal (fq468-tape-pin 'append-seen k outs) 0)
                 (< (fq676-pin 'winner-seen k outs) 4019)
                 (< (fq676-pin 'tape-seen k outs) 2049)))
   :hints (("Goal"
            :in-theory (e/d (fq684-ram-port-equations-p fq684-ram-ports
                             fq684-ram-clock-p fq676-clock-p fq684-publication
                             fq684-ram-erase-p fq684-ram-extend-p fq684-ram-extend
                             fq684-ram-erase unsigned-byte-p acl2::integer-range-p)
                            ((tau-system) fq468-clock))
            :do-not-induct t))
   :rule-classes nil))


(local
 (defthm fq684-publication-edge
   (let* ((outs (fq468-outputs envs initst))
          (word (fq676-pin 'winner-seen k outs)))
     (implies (and (fq676-reached-p k outs)
                   (fq684-ram-clock-p k envs outs) (fq684-win-clock-p k envs outs)
                   (fq684-publication k outs) (fq676-transfer-result-p k outs)
                   (fq684-bound k outs winners rec))
              (and (equal (fq676-pin 'phase-seen k outs) 21)
                   (equal (fq684-notice k outs winners) (list word))
                   (equal (fq684-win-pin 'generated (+ 2 k) outs) word)
                   (equal (fq684-ram-next tape k outs) (append tape (list word))))))
   :hints (("Goal"
            :use (fq684-ram-g50-actual-write-enables-and-count fq684-win-g50-one-edge
                  (:instance fq684-publication-inputs (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq684-bound fq684-winner-invariant fq684-notice (:e fq684-live)
                             fq676-transfer-result-p fq676-step-effect
                             fq684-ram-next fq684-publication fq684-ram-write)
                            ((tau-system) fq468-outputs nth binary-append))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-publication-exit
   (implies (and (fq684-flow-at k outs) (fq676-transfer-result-p k outs)
                 (fq684-ram-port-equations-p k outs)
                 (fq684-ram-clock-p k envs outs)
                 (fq684-publication k outs))
            (or (equal (fq676-pin 'phase-seen (+ 2 k) outs) 22)
                (and (equal (fq676-pin 'phase-seen (+ 2 k) outs) 31)
                     (equal (fq676-pin 'fail-seen (+ 2 k) outs) 1))))
   :hints (("Goal"
            :use fq684-publication-inputs
            :in-theory (e/d (fq684-flow-at fq684-flow (:e fq684-live)
                             fq676-transfer-result-p fq676-step-effect)
                            ((tau-system)))
            :do-not-induct t))
   :rule-classes nil))


(defthm fq684-g50-even-a-faulting-publication-has-its-own-winner
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n))
         (word (fq676-pin 'winner-seen k outs)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-ram-clock-p k envs outs) (fq684-win-clock-p k envs outs)
                  (fq684-win-history reset n envs outs) (fq684-publication k outs))
             (and (equal (fq676-pin 'phase-seen k outs) 21)
                  (equal (fq684-winners reset (+ 1 n) outs) (list word))
                  (equal (fq684-win-pin 'generated (+ 2 k) outs) word)
                  (equal (fq684-tape reset (+ 1 n) outs)
                         (append (fq684-tape reset n outs) (list word)))
                  (or (equal (fq676-pin 'phase-seen (+ 2 k) outs) 22)
                      (and (equal (fq676-pin 'phase-seen (+ 2 k) outs) 31)
                           (equal (fq676-pin 'fail-seen (+ 2 k) outs) 1))))))
  :hints (("Goal"
           :use (fq684-g50-transcript-through-every-prefix fq684-g50-winner-history
                 (:instance fq684-winners-step (outs (fq468-outputs envs initst)))
                 (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                            (end (fq684-time reset n)) (slot 0))
                 (:instance fq684-g50-one-clock-tracks-the-replay-frontier (k (fq684-time reset n)))
                 (:instance fq676-g50-one-clock-preserves-the-invariant-and-classifies-step
                            (k (fq684-time reset n)))
                 (:instance fq684-ram-g50-actual-write-enables-and-count (k (fq684-time reset n)))
                 (:instance fq684-ram-run-advance (outs (fq468-outputs envs initst))
                            (k (fq684-time reset n)))
                 (:instance fq684-publication-exit (outs (fq468-outputs envs initst))
                            (k (fq684-time reset n)))
                 (:instance fq684-publication-edge
                            (k (fq684-time reset n))
                            (tape (fq684-tape reset n (fq468-outputs envs initst)))
                            (rec (fq684-transcript reset n (fq468-outputs envs initst)))
                            (winners (fq684-winners reset n (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '((:e natp) fq684-ram-clock-p fq684-tracked fq684-winner-at fq684-tape))
           :do-not-induct t))
  :rule-classes nil)
