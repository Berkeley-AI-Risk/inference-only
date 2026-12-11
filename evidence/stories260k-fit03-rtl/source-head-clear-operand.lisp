(in-package "SV")
(include-book "source-head-mac-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-head-clear-operand-paths* '(("core" . "arg0")))
(defconst *s03-head-clear-operand-equations* (s03-work-low-equations *s03-head-clear-operand-paths*))
(defconst *s03-head-clear-pc-binding* (list (cons *s03-core-saved-pc-key* 98)))

(local (defthmd s03-the-clear-operand-equation-reads-the-cropped-pc-and-is-zero-at-98
  (and (s03-core-probe-miters-pass-p
         *s03-head-clear-operand-equations*
         (s03-specialize-logit-operands *s03-head-clear-operand-equations* *s03-crop-core-arg-pc-binding*))
       (s03-core-probe-miters-pass-p
         (s03-specialize-logit-operands *s03-head-clear-operand-equations* *s03-head-clear-pc-binding*) '(0)))
  :hints (("Goal" :in-theory (union-theories '((:e s03-specialize-logit-operands) (:e s03-core-probe-miters-pass-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-argument-specialization-evaluates-with-the-bound-pc
  (equal (svexlist-eval (s03-specialize-logit-operands xs bindings) env)
         (svexlist-eval xs (append (svex-alist-eval bindings env) env)))
  :hints (("Goal" :in-theory (union-theories '(s03-specialize-logit-operands return-last svexlist-rewrite-top-correct
                                              svexlist-eval-of-svexlist-compose)
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-clear-pc-binding-matches-the-cropped-saved-program-counter-at-98
  (implies (equal (svex-eval *s03-output-core-pc-is-cropped* env) 98)
    (equal (svex-alist-eval *s03-crop-core-arg-pc-binding* env)
           (svex-alist-eval *s03-head-clear-pc-binding* env)))
  :hints (("Goal" :in-theory (union-theories '(svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                              (:e svar-p) (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-clear-operand-is-zero-when-its-measured-pc-is-98
  (implies (equal (svex-eval *s03-output-core-pc-is-cropped* env) 98)
    (equal (svexlist-eval *s03-head-clear-operand-equations* env) '(0)))
  :hints (("Goal"
           :use (s03-the-clear-operand-equation-reads-the-cropped-pc-and-is-zero-at-98
                 s03-the-clear-pc-binding-matches-the-cropped-saved-program-counter-at-98
                 (:instance s03-core-probe-miters-denote (xs *s03-head-clear-operand-equations*)
                            (ys (s03-specialize-logit-operands *s03-head-clear-operand-equations* *s03-crop-core-arg-pc-binding*)))
                 (:instance s03-core-probe-miters-denote (ys '(0))
                            (xs (s03-specialize-logit-operands *s03-head-clear-operand-equations* *s03-head-clear-pc-binding*)))
                 (:instance s03-argument-specialization-evaluates-with-the-bound-pc
                            (xs *s03-head-clear-operand-equations*) (bindings *s03-crop-core-arg-pc-binding*))
                 (:instance s03-argument-specialization-evaluates-with-the-bound-pc
                            (xs *s03-head-clear-operand-equations*) (bindings *s03-head-clear-pc-binding*)))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-physical-logit-clear-instruction-selects-immediate-zero
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-head-contact "pc" pre) 98)
      (equal (s03-head-contact "arg0" pre) 0)))
  :hints (("Goal"
           :use (s03-the-compiled-clear-operand-is-zero-when-its-measured-pc-is-98
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-head-clear-operand-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-logit-operand-register-paths*)))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths svexlist-eval-of-cons
                                        (:e s03-work-low-equations) (:e s03-known-measured-paths-p) (:e svar)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
