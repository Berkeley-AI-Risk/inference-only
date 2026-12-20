(in-package "SV")

(include-book "step-tape-phase-cases" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun fq661-phase-case-forms (cases)
  (if (endp cases)
      nil
    (cons (list (car cases) (fq661-step-data-hyp (car cases)))
          (fq661-phase-case-forms (cdr cases)))))

(defmacro fq661-define-phase-case-p ()
  `(defund fq661-step-phase-case-p (which k outs)
     (let ,(fq661-binary-contact-bindings *fq661-step-phase-contacts*)
       (declare (ignorable ,@(strip-cadrs *fq661-step-phase-contacts*)))
       (case which ,@(fq661-phase-case-forms (fq661-step-phase-cases))))))

(fq661-define-phase-case-p)

(defun fq661-step-sampled-case-name (case)
  (acl2::packn-pos (list 'fq661-g50-sampled-step-phase- case) 'fq661-step-busy-phase-p))

(defun fq661-sampled-case-theorem (case)
  `(defthm ,(fq661-step-sampled-case-name case)
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq661-step-phase-pin 'phase-seen k outs))
         (after (+ 2 k))
         (next-phase (fq661-step-phase-pin 'phase-seen after outs))
         (next-fail (fq661-step-phase-pin 'fail-seen after outs)))
    (implies (and (fq661-step-phase-clock-p k envs outs)
                  (fq661-step-released-p k outs)
                  (fq661-step-clear-low-p k outs)
                  (fq661-step-busy-phase-p phase)
                  (fq661-step-phase-case-p ',case k outs))
             (or (and (equal next-fail 1) (equal next-phase 31))
                 (and (equal next-fail 0)
                      (or (fq661-step-busy-phase-p next-phase)
                          (and (equal phase 20) (equal next-phase 21)))))))
  :hints (("Goal"
           :use ((:instance ,(fq661-step-phase-lift case)
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq661-step-phase-clock-p fq661-step-phase-pin fq661-step-binary-contacts-p
                            fq661-step-phase-case-p
                            fq661-step-released-p fq661-step-clear-low-p fq468-clock fq468-outputs
                            (:e fq661-step-phase-ports-fsm-output-map) (:e fq661-step-phase-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))


(defun fq661-sampled-case-events (cases)
  (if (endp cases)
      nil
    (cons (fq661-sampled-case-theorem (car cases))
          (fq661-sampled-case-events (cdr cases)))))

(make-event (cons 'progn (fq661-sampled-case-events (fq661-step-phase-cases))))

(defun fq661-sampled-case-names (cases)
  (if (endp cases)
      nil
    (cons (fq661-step-sampled-case-name (car cases))
          (fq661-sampled-case-names (cdr cases)))))

(make-event
 `(defthm fq661-g50-the-sampled-step-phase-continues-or-reaches-an-exit
    (let* ((outs (fq468-outputs envs initst))
           (phase (fq661-step-phase-pin 'phase-seen k outs))
           (after (+ 2 k))
           (next-phase (fq661-step-phase-pin 'phase-seen after outs))
           (next-fail (fq661-step-phase-pin 'fail-seen after outs)))
      (implies (and (fq661-step-phase-clock-p k envs outs)
                    (fq661-step-released-p k outs)
                    (fq661-step-clear-low-p k outs)
                    (fq661-step-busy-phase-p phase))
               (or (and (equal next-fail 1) (equal next-phase 31))
                   (and (equal next-fail 0)
                        (or (fq661-step-busy-phase-p next-phase)
                            (and (equal phase 20) (equal next-phase 21)))))))
    :hints (("Goal"
             :use ,(fq661-sampled-case-names (fq661-step-phase-cases))
             :in-theory (union-theories (theory 'minimal-theory)
                                       '(fq661-step-phase-case-p))
             :do-not-induct t))
    :rule-classes nil))
