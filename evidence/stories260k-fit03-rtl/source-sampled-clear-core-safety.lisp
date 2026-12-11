(in-package "SV")
(include-book "source-sampled-parked-core-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-clear-divider-state-expressions* (s03-iterative-bound-next :divider)))
(local (defconst *s03-clear-root-state-expressions* (s03-iterative-bound-next :root)))

(local (make-event
  (s260-lrat-equality-event '*s03-clear-divider-state-proof*
    (s03-clear-with-nonzero-observation *s03-clear-divider-state-expressions*) 0)))

(local (make-event
  (s260-lrat-equality-event '*s03-clear-root-state-proof*
    (s03-clear-with-nonzero-observation *s03-clear-root-state-expressions*) 0)))

(local (defthmd s03-clear-checks-all-eleven-divider-and-eight-root-state-words
  (and (equal (len *s03-clear-divider-state-expressions*) 11)
       (equal (len *s03-clear-root-state-expressions*) 8)
       (s260-checked-equality-p (s03-clear-with-nonzero-observation *s03-clear-divider-state-expressions*)
                               0 *s03-clear-divider-state-proof*)
       (s260-checked-equality-p (s03-clear-with-nonzero-observation *s03-clear-root-state-expressions*)
                               0 *s03-clear-root-state-proof*))
  :hints (("Goal" :in-theory (union-theories '((:e len) (:e equal) (:e s03-clear-with-nonzero-observation)
                                             (:e s260-checked-equality-p))
                                            (theory 'minimal-theory))))))

(local (defthm s03-the-clear-rising-clock-binding-retains-the-leading-clock-pin
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthm s03-the-clear-low-phase-has-the-literal-zero-clock
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-the-iterative-clear-rising-bindings-compose-with-the-current-source-environment
  (equal (append (svex-alist-eval *s03-head-cursor-rising-clock-bindings* env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-the-clear-rising-clock-binding-retains-the-leading-clock-pin
                            (updates *s03-service-low-state*))
                 s03-the-clear-low-phase-has-the-literal-zero-clock
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*)))
           :in-theory (union-theories '(s03-engine-rising-env (:e svex-alist-compose) acons binary-append
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-composed-iterative-clear-expressions-evaluate-at-the-source-work-edge
  (equal (svex-alist-eval *s03-head-composed-state-transition* env) (mv-nth 0 (s03-work-edge env)))
  :hints (("Goal"
           :use (s03-the-iterative-clear-rising-bindings-compose-with-the-current-source-environment
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-head-cursor-rising-clock-bindings*)))
           :in-theory (union-theories '(s03-work-edge
                                        mv-nth car-cons cdr-cons (:e svex-alist-compose) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-clear-expression-samples-the-selected-saved-iterative-registers
  (equal (svexlist-eval (s03-iterative-bound-next engine) env)
         (s03-iterative-engine-saved engine (mv-nth 0 (s03-work-edge env))))
  :hints (("Goal"
           :use s03-the-composed-iterative-clear-expressions-evaluate-at-the-source-work-edge
           :in-theory (union-theories '(s03-iterative-bound-next s03-iterative-engine-saved return-last
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-measured-clear-edge-zeroes-every-saved-divider-and-root-register
  (b* (((mv next pre &) (s03-work-edge env)))
    (implies (equal (s260-pin "clear" pre) 1)
      (and (equal (s03-iterative-engine-saved :divider next) '(0 0 0 0 0 0 0 0 0 0 0))
           (equal (s03-iterative-engine-saved :root next) '(0 0 0 0 0 0 0 0)))))
  :hints (("Goal"
           :use (s03-clear-checks-all-eleven-divider-and-eight-root-state-words
                 (:instance s03-the-clear-expression-samples-the-selected-saved-iterative-registers (engine :divider))
                 (:instance s03-the-clear-expression-samples-the-selected-saved-iterative-registers (engine :root))
                 (:instance s03-a-checked-clear-conflict-certificate-proves-the-observations-are-zero
                            (expressions *s03-clear-divider-state-expressions*) (proof *s03-clear-divider-state-proof*))
                 (:instance s03-a-checked-clear-conflict-certificate-proves-the-observations-are-zero
                            (expressions *s03-clear-root-state-expressions*) (proof *s03-clear-root-state-proof*)))
           :in-theory (union-theories '((:e s03-iterative-bound-next) (:e repeat) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-the-released-clear-clock-reestablishes-the-core-safety-needed-for-the-next-request
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (equal (car pin) 1) (equal (s260-pin "clear" pre) 1))
      (s03-sampled-parked-core-safety-p next)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-measured-clear-edge-zeroes-every-saved-divider-and-root-register
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-measured-clear-clock-resets-the-saved-core-fault
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 stories260k-fit03-a-released-exponential-clock-preserves-the-saved-response-invariant)
           :in-theory (union-theories '(s03-sampled-parked-core-safety-p s03-trained-work-edge
                                        s03-head-contact s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e s03-typed-idle-engine-p) (:e s260-child-paths) (:e endp) (:e svar) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
