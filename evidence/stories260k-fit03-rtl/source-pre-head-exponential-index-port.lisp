(in-package "SV")
(include-book "source-pre-head-trained-exponential"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-child-exponential-index-equation-is-the-physical-index-probe
  (s260-rom-equivalent-p
   64 t
   (list (nth 1 (s03-exponential-pre-equations *s03-physical-exp-input-paths*)))
   (s03-work-low-equations '(("core" . "exp_index"))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-rom-equivalent-p) (:e s03-exponential-pre-equations)
                                        (:e s03-work-low-equations) (:e nth) (:e cons))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-second-exponential-input-reads-the-second-compiled-expression
  (implies (and (consp terms) (consp (cdr terms)))
    (equal (list (nth 1 (svexlist-eval terms env)))
           (svexlist-eval (list (cadr terms)) env)))
  :hints (("Goal"
           :expand ((svexlist-eval terms env) (svexlist-eval (cdr terms) env))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil nth
                                        car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-physical-child-exponential-index-is-the-signed-operand-clamp
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (operand (s03-head-contact "arg0" pre))
       (index (s03-exp-index-of-signed-word operand)))
    (implies (unsigned-byte-p 64 operand)
      (and (equal (nth 1 (s03-physical-exp-input-values env)) index)
           (natp index)
           (<= index 4096))))
  :hints (("Goal"
           :use (s03-the-child-exponential-index-equation-is-the-physical-index-probe
                 (:instance s260-rom-equivalent-denotes
                            (depth 64) (listp t)
                            (a (list (nth 1 (s03-exponential-pre-equations *s03-physical-exp-input-paths*))))
                            (b (s03-work-low-equations '(("core" . "exp_index")))))
                 (:instance s03-the-second-exponential-input-reads-the-second-compiled-expression
                            (terms (s03-exponential-pre-equations *s03-physical-exp-input-paths*)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths '(("core" . "exp_index"))))
                 stories260k-fit03-the-physical-exponential-index-is-the-fitted-clamp-of-the-measured-signed-operand)
           :in-theory (union-theories '(s03-physical-exp-input-values s03-measured-paths s03-head-contact
                                        unsigned-byte-p integer-range-p natp cons-equal car-cons cdr-cons
                                        (:e s03-exponential-pre-equations) (:e s03-work-low-equations)
                                        (:e s03-known-measured-paths-p)
                                        (:e expt) (:e endp) (:e consp) (:e nth) (:e svar) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
