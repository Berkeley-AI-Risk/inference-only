(in-package "SV")
(include-book "source-pre-head-trained-exponential"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defconst *s03-exp-reset-and-clear-paths* '(("core" . "rst_n") ("core" . "cancel"))))

(local (defund s03-select-exp-reset-and-clear (words)
  (list (caddr words) (cadddr words))))

(local (defthmd s03-the-exponential-child-reset-and-clear-expressions-agree-with-the-parent
  (s260-rom-equivalent-p
   64 t (s03-select-exp-reset-and-clear (s03-exponential-pre-equations *s03-physical-exp-input-paths*))
   (s03-work-low-equations *s03-exp-reset-and-clear-paths*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-rom-equivalent-p) (:e s03-select-exp-reset-and-clear)
                                        (:e s03-exponential-pre-equations) (:e s03-work-low-equations))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reset-and-clear-expressions-evaluate-to-the-numbered-exponential-inputs
  (implies (consp (cdddr forms))
    (equal (svexlist-eval (s03-select-exp-reset-and-clear forms) env)
           (s03-select-exp-reset-and-clear (svexlist-eval forms env))))
  :hints (("Goal"
           :expand ((svexlist-eval forms env) (svexlist-eval (cdr forms) env)
                    (svexlist-eval (cddr forms) env) (svexlist-eval (cdddr forms) env))
           :in-theory (union-theories '(s03-select-exp-reset-and-clear svexlist-eval-of-cons svexlist-eval-nil
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-exponential-child-reset-and-clear-are-the-measured-source-controls
  (let ((pre (mv-nth 1 (s03-work-edge env)))
        (inputs (s03-physical-exp-input-values env)))
    (and (equal (caddr inputs) (s03-head-contact "rst_n" pre))
         (equal (cadddr inputs) (s03-head-contact "cancel" pre))))
  :hints (("Goal"
           :use (s03-the-exponential-child-reset-and-clear-expressions-agree-with-the-parent
                 (:instance s260-rom-equivalent-denotes
                            (depth 64) (listp t)
                            (a (s03-select-exp-reset-and-clear
                                 (s03-exponential-pre-equations *s03-physical-exp-input-paths*)))
                            (b (s03-work-low-equations *s03-exp-reset-and-clear-paths*)))
                 (:instance s03-the-reset-and-clear-expressions-evaluate-to-the-numbered-exponential-inputs
                            (forms (s03-exponential-pre-equations *s03-physical-exp-input-paths*)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-exp-reset-and-clear-paths*)))
           :in-theory (union-theories '(s03-physical-exp-input-values s03-select-exp-reset-and-clear
                                        s03-measured-paths s03-head-contact car-cons cdr-cons cons-equal
                                        (:e s03-exponential-pre-equations) (:e s03-work-low-equations)
                                        (:e s03-known-measured-paths-p) (:e zp) (:e binary-+) (:e consp) (:e cons) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
