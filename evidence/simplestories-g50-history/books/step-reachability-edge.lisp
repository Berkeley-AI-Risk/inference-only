(in-package "SV")

(include-book "step-reachability-cases" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-committed-prefix-reset" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq676-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq676-step-ports-fsm-output-map))) (nth k outs)))

(defund fq676-reached-p (k outs)
  (fq676-shell-invariant (fq676-pin 'phase-seen k outs)
                         (fq676-pin 'fail-seen k outs)
                         (fq676-pin 'owner-seen k outs)
                         (fq676-pin 'tape-seen k outs)
                         (fq676-pin 'committed-seen k outs)
                         (fq676-pin 'position-seen k outs)))

(defund fq676-transfer-result-p (k outs)
  (fq676-step-effect (fq676-pin 'step-take k outs) (fq676-pin 'need-replay k outs)
                     (fq676-pin 'phase-seen k outs) (fq676-pin 'committed-seen k outs)
                     (fq676-pin 'tape-seen k outs) (fq676-pin 'reset-low-seen k outs)
                     (fq676-pin 'reset-rise-seen (+ 1 k) outs)
                     (fq676-pin 'reset-after-seen (+ 2 k) outs)
                     (fq676-pin 'clear-rise-seen (+ 1 k) outs)
                     (fq676-pin 'phase-seen (+ 2 k) outs) (fq676-pin 'fail-seen (+ 2 k) outs)
                     (fq676-pin 'position-seen (+ 2 k) outs) (fq676-pin 'tape-seen (+ 2 k) outs)))

(defun fq676-pin-bindings (contacts)
  (if (endp contacts)
      nil
    (cons (list (cadar contacts)
                (list 'fq676-pin (list 'quote (nth 3 (car contacts))) 'k 'outs))
          (fq676-pin-bindings (cdr contacts)))))

; The six inductive registers are deliberately excluded from the clock
; assumptions, including their bit widths. Reset may change at any sample.
(defun fq676-defined-clauses (contacts)
  (if (endp contacts)
      nil
    (let* ((entry (car contacts))
           (group (nth 6 entry))
           (width (list 'unsigned-byte-p (nth 5 entry) (cadr entry))))
      (cons (if group (list 'implies (fq676-case-hyp group) width) width)
            (fq676-defined-clauses (cdr contacts))))))

(defmacro fq676-define-contacts ()
  `(defund fq676-contacts-defined-p (k outs)
     (let ,(fq676-pin-bindings *fq676-contacts*)
       (declare (ignorable ,@(strip-cadrs *fq676-registers*)))
       (and ,@(fq676-defined-clauses (fq676-remove-registers *fq676-contacts*))))))

(fq676-define-contacts)

(defund fq676-clock-p (k envs outs)
  (and (fq468-clock (fq676-step-ports-fsm-constraints) k envs outs)
       (unsigned-byte-p 1 (fq676-pin 'reset-low-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'reset-rise-seen (+ 1 k) outs))
       (unsigned-byte-p 1 (fq676-pin 'reset-after-seen (+ 2 k) outs))
       (unsigned-byte-p 1 (fq676-pin 'clear-low-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'clear-rise-seen (+ 1 k) outs))
       (fq676-contacts-defined-p k outs)))

(local
 (defthm fq676-register-widths
   (implies (fq676-reached-p k outs)
            (and (unsigned-byte-p 5 (fq676-pin 'phase-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'fail-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'owner-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'tape-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'committed-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'position-seen k outs))))
   :hints (("Goal" :in-theory (enable fq676-reached-p fq676-shell-invariant)))
   :rule-classes nil))

(local
 (defthm fq676-reset-and-history-share-the-core-clock
   (equal (fq468-shell-committed-prefix-reset-ports-fsm-constraints)
          (fq676-step-ports-fsm-constraints))
   :hints (("Goal"
            :in-theory (union-theories (theory 'minimal-theory)
                        '((:e fq468-shell-committed-prefix-reset-ports-fsm-constraints)
                          (:e fq676-step-ports-fsm-constraints)))))
   :rule-classes nil))

(defthm fq676-g50-board-reset-establishes-the-replay-invariant
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-shell-committed-prefix-reset-clock k envs outs)
             (fq676-reached-p (+ 2 k) outs)))
  :hints (("Goal"
           :use (fq676-reset-and-history-share-the-core-clock
                 (:instance fq676-g50-reset-initializes-the-shell-registers
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-shell-committed-prefix-reset-clock fq468-clock fq468-outputs
                            fq676-reached-p fq676-pin (:e fq676-shell-invariant)
                            (:e fq676-step-ports-fsm-output-map) (:e fq676-step-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq676-case-forms (cases)
  (if (endp cases)
      nil
    (cons (list (car cases) (fq676-case-hyp (car cases)))
          (fq676-case-forms (cdr cases)))))

(defmacro fq676-define-case-p ()
  `(defund fq676-case-p (which k outs)
     (let ,(fq676-pin-bindings *fq676-contacts*)
       (declare (ignorable ,@(strip-cadrs *fq676-contacts*)))
       (case which ,@(fq676-case-forms (reverse (fq676-cases)))))))

(fq676-define-case-p)

(defun fq676-sample-name (case)
  (fq676-phase-event 'fq676-sampled- case))

(defun fq676-sampled-case-events (cases)
  (if (endp cases)
      nil
    (let ((case (car cases)))
      (cons
       `(local
         (defthm ,(fq676-sample-name case)
           (let ((outs (fq468-outputs envs initst)))
             (implies (and (fq676-reached-p k outs)
                           (fq676-clock-p k envs outs)
                           (fq676-case-p ',case k outs))
                      (and (fq676-reached-p (+ 2 k) outs)
                           (fq676-transfer-result-p k outs))))
           :hints (("Goal"
                    :use ((:instance fq676-register-widths (outs (fq468-outputs envs initst)))
                          (:instance ,(fq676-lift-name case)
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                    :in-theory (e/d (fq676-clock-p fq676-contacts-defined-p fq676-case-p
                                     fq676-reached-p fq676-transfer-result-p fq676-pin
                                     fq468-clock fq468-outputs
                                     (:e fq676-step-ports-fsm-output-map) (:e fq676-step-spec))
                                    ((tau-system) fsm-eval g50-candidate-board-fsm
                                     lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                                     lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                     (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
                    :do-not-induct t))
           :rule-classes nil))
       (fq676-sampled-case-events (cdr cases))))))

(defun fq676-sampled-names (cases)
  (if (endp cases)
      nil
    (cons (fq676-sample-name (car cases)) (fq676-sampled-names (cdr cases)))))

(encapsulate nil
 (make-event (cons 'progn (fq676-sampled-case-events (fq676-cases))))
 (make-event
  `(defthm fq676-g50-one-clock-preserves-the-invariant-and-classifies-step
     (let ((outs (fq468-outputs envs initst)))
       (implies (and (fq676-reached-p k outs)
                     (fq676-clock-p k envs outs))
                (and (fq676-reached-p (+ 2 k) outs)
                     (fq676-transfer-result-p k outs))))
     :hints (("Goal"
              :use ,(fq676-sampled-names (fq676-cases))
              :in-theory (union-theories (theory 'minimal-theory) '(fq676-case-p))
              :do-not-induct t))
     :rule-classes nil)))
