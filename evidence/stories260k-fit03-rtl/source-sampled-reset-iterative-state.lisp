(in-package "SV")
(include-book "source-pre-head-iterative-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-evaluating-a-clock-binding-retains-its-leading-literal-value
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-the-literal-low-clock-binding-has-its-declared-value
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-the-composed-clock-uses-the-actual-rising-environment
  (equal (append (svex-alist-eval *s03-head-cursor-rising-clock-bindings* env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-evaluating-a-clock-binding-retains-its-leading-literal-value
                            (updates *s03-service-low-state*))
                 s03-the-literal-low-clock-binding-has-its-declared-value
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*)))
           :in-theory (union-theories '(s03-engine-rising-env acons binary-append car-cons cdr-cons
                                        (:e svex-alist-compose))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-composed-clock-evaluates-to-the-actual-saved-successor
  (equal (svex-alist-eval *s03-head-composed-state-transition* env) (mv-nth 0 (s03-work-edge env)))
  :hints (("Goal"
           :use (s03-the-composed-clock-uses-the-actual-rising-environment
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-head-cursor-rising-clock-bindings*)))
           :in-theory (union-theories '(s03-work-edge mv-nth car-cons cdr-cons (:e svex-alist-compose) (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-iterative-next-expressions-project-actual-saved-registers
  (equal (svexlist-eval (s03-iterative-bound-next engine) env)
         (s03-iterative-engine-saved engine (mv-nth 0 (s03-work-edge env))))
  :hints (("Goal"
           :use s03-the-composed-clock-evaluates-to-the-actual-saved-successor
           :in-theory (union-theories '(s03-iterative-bound-next s03-iterative-engine-saved
                                        return-last svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-asserted-reset-binds-the-external-source-reset-input
  (s260-binding-agrees-p '(("rst_n" . 0)) (s03-source-edge-environment prior (list 0 rx) common))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-source-edge-environment acons svex-env-lookup-of-cons-split)))))

(local (defthmd s03-reset-specializes-all-clocked-iterative-registers-to-the-zero-words
  (and (s03-four-state-list-equal-p
        (s260-specialize-expressions (s03-iterative-bound-next :divider) '(("rst_n" . 0)))
        '(0 0 0 0 0 0 0 0 0 0 0))
       (s03-four-state-list-equal-p
        (s260-specialize-expressions (s03-iterative-bound-next :root) '(("rst_n" . 0)))
        '(0 0 0 0 0 0 0 0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-list-equal-p) (:e s260-specialize-expressions)
                                        (:e s03-iterative-bound-next))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-first-effective-reset-clears-every-saved-divider-and-root-register
  (b* ((env (s03-source-edge-environment prior (list 0 rx) common))
       ((mv next & &) (s03-work-edge env)))
    (and (equal (s03-iterative-engine-saved :divider next) '(0 0 0 0 0 0 0 0 0 0 0))
         (equal (s03-iterative-engine-saved :root next) '(0 0 0 0 0 0 0 0))))
  :hints (("Goal"
           :use (s03-the-asserted-reset-binds-the-external-source-reset-input
                 s03-reset-specializes-all-clocked-iterative-registers-to-the-zero-words
                 (:instance s03-the-iterative-next-expressions-project-actual-saved-registers
                            (engine :divider) (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s03-the-iterative-next-expressions-project-actual-saved-registers
                            (engine :root) (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-iterative-bound-next :divider)) (bindings '(("rst_n" . 0)))
                            (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-iterative-bound-next :root)) (bindings '(("rst_n" . 0)))
                            (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions (s03-iterative-bound-next :divider) '(("rst_n" . 0))))
                            (ys '(0 0 0 0 0 0 0 0 0 0 0)) (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions (s03-iterative-bound-next :root) '(("rst_n" . 0))))
                            (ys '(0 0 0 0 0 0 0 0)) (env (s03-source-edge-environment prior (list 0 rx) common))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
