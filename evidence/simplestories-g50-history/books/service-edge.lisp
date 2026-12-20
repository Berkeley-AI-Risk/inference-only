(in-package "SV")
(include-book "service-flow" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq684-cursor-at (k outs)
  (fq684-cursor (fq676-pin 'phase-seen k outs) (fq676-pin 'fail-seen k outs)
                (fq676-pin 'tape-seen k outs) (fq676-pin 'committed-seen k outs)
                (fq676-pin 'position-seen k outs)))

(defund fq684-flow-at (k outs)
  (let ((after (+ 2 k)))
    (fq684-flow
     (fq676-pin 'phase-seen k outs) (fq676-pin 'tape-seen k outs)
     (fq676-pin 'committed-seen k outs) (fq676-pin 'position-seen k outs)
     (fq676-pin 'step-take k outs) (fq676-pin 'token-take-seen k outs)
     (fq676-pin 'reset-low-seen k outs) (fq676-pin 'reset-rise-seen (+ 1 k) outs)
     (fq676-pin 'reset-after-seen after outs) (fq676-pin 'clear-low-seen k outs)
     (fq676-pin 'complete-seen k outs) (fq676-pin 'extra-row-seen k outs)
     (fq676-pin 'phase-seen after outs) (fq676-pin 'fail-seen after outs)
     (fq676-pin 'tape-seen after outs) (fq676-pin 'committed-seen after outs)
     (fq676-pin 'position-seen after outs))))

(defund fq684-flow-low (k outs)
  (let ((after (+ 2 k)))
    (fq684-flow
     (fq676-pin 'phase-seen k outs) (fq676-pin 'tape-seen k outs)
     (fq676-pin 'committed-seen k outs) (fq676-pin 'position-seen k outs)
     (fq676-pin 'step-take k outs) (fq676-pin 'token-take-seen k outs)
     (fq676-pin 'reset-low-seen k outs) (fq676-pin 'reset-rise-seen (+ 1 k) outs)
     (fq676-pin 'reset-after-seen after outs) (fq676-pin 'clear-low-seen k outs)
     (fq676-pin 'complete-seen k outs) (fq676-pin 'extra-row-seen k outs)
     (4vec->lower (fq676-pin 'phase-seen after outs)) (4vec->lower (fq676-pin 'fail-seen after outs))
     (4vec->lower (fq676-pin 'tape-seen after outs)) (4vec->lower (fq676-pin 'committed-seen after outs))
     (4vec->lower (fq676-pin 'position-seen after outs)))))

(local
 (defthm fq684-register-widths
   (implies (fq676-reached-p k outs)
            (and (unsigned-byte-p 5 (fq676-pin 'phase-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'fail-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'owner-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'tape-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'committed-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'position-seen k outs))))
   :hints (("Goal" :in-theory (enable fq676-reached-p fq676-shell-invariant)))
   :rule-classes nil))

(defthm fq684-g50-reset-starts-idle
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-shell-committed-prefix-reset-clock k envs outs)
             (and (fq684-cursor-at (+ 2 k) outs)
                  (equal (fq676-pin 'phase-seen (+ 2 k) outs) 0)
                  (equal (fq676-pin 'committed-seen (+ 2 k) outs) 0)
                  (equal (fq676-pin 'tape-seen (+ 2 k) outs) 0))))
  :hints (("Goal"
           :use ((:instance fq676-g50-reset-initializes-the-shell-registers
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-shell-committed-prefix-reset-clock fq468-clock fq468-outputs
                            fq684-cursor-at fq676-pin (:e fq684-cursor) (:e fq468-shell-committed-prefix-reset-ports-fsm-constraints)
                            (:e fq676-step-ports-fsm-constraints)
                            (:e fq676-step-ports-fsm-output-map) (:e fq676-step-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq684-sample-name (case)
  (fq676-phase-event 'fq684-sampled- case))

(defun fq684-sampled-case-events (cases)
  (if (endp cases)
      nil
    (let ((case (car cases)))
      (cons
       `(local
         (defthm ,(fq684-sample-name case)
           (let ((outs (fq468-outputs envs initst)))
             (implies (and (fq684-cursor-at k outs) (fq676-reached-p k outs)
                           (fq676-clock-p k envs outs)
                           (fq676-case-p ',case k outs))
                      (fq684-flow-low k outs)))
           :hints (("Goal"
                    :use ((:instance fq684-register-widths (outs (fq468-outputs envs initst)))
                          (:instance ,(fq684-flow-name case)
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                    :in-theory (e/d (fq676-clock-p fq676-contacts-defined-p fq676-case-p
                                     fq676-reached-p fq684-cursor-at fq684-flow-low fq676-pin
                                     fq468-clock fq468-outputs
                                     (:e fq676-step-ports-fsm-output-map) (:e fq676-step-spec))
                                    ((tau-system) fsm-eval g50-candidate-board-fsm
                                     lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                                     lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                     (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
                    :do-not-induct t))
           :rule-classes nil))
       (fq684-sampled-case-events (cdr cases))))))

(defun fq684-sampled-names (cases)
  (if (endp cases)
      nil
    (cons (fq684-sample-name (car cases)) (fq684-sampled-names (cdr cases)))))

(encapsulate nil
 (make-event (cons 'progn (fq684-sampled-case-events (fq676-cases))))
 (make-event
  `(defthm fq684-g50-clock-low
     (let ((outs (fq468-outputs envs initst)))
       (implies (and (fq684-cursor-at k outs) (fq676-reached-p k outs)
                     (fq676-clock-p k envs outs))
                (fq684-flow-low k outs)))
     :hints (("Goal"
              :use ,(fq684-sampled-names (fq676-cases))
              :in-theory (union-theories (theory 'minimal-theory) '(fq676-case-p))
              :do-not-induct t))
     :rule-classes nil)))

; #676 establishes that the sampled successors are actual integers.
; This lets us replace the low rails used by the bit proof throughout.
(local
 (defthm fq684-no-x-in-successor
   (implies (fq676-reached-p (+ 2 k) outs)
            (equal (fq684-flow-low k outs) (fq684-flow-at k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq684-flow-low fq684-flow-at fq676-reached-p
                             fq676-shell-invariant unsigned-byte-p acl2::integer-range-p
                             4vec->lower)
                            ((tau-system) fq684-flow))))
   :rule-classes nil))

(defthm fq684-g50-one-clock-tracks-the-replay-frontier
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq684-cursor-at k outs) (fq676-reached-p k outs)
                  (fq676-clock-p k envs outs))
             (and (fq684-flow-at k outs)
                  (fq684-cursor-at (+ 2 k) outs))))
  :hints (("Goal"
           :use (fq684-g50-clock-low fq676-g50-one-clock-preserves-the-invariant-and-classifies-step
                 (:instance fq684-no-x-in-successor (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq684-flow-at fq684-flow fq684-cursor-at))
           :do-not-induct t))
  :rule-classes nil)
