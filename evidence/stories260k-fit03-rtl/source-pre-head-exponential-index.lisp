(in-package "SV")
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-exp-index-of-signed-word (operand)
  (max 0 (min 4096 (logext 64 operand))))

(local (defconst *s03-exp-index-operand-paths* '(("core" . "arg0"))))
(local (defconst *s03-exp-index-output-paths* '(("core" . "exp_index"))))
(local (defconst *s03-exp-index-expression*
  (list (s14-node "exp_index" 13 (list (cons "arg0" "arg0"))))))

(local (defthmd s03-the-actual-exponential-address-is-the-compiled-argument-clamp
  (s03-pre-probe-cut-p '("arg0") *s03-exp-index-operand-paths*
                      *s03-exp-index-output-paths* *s03-exp-index-expression*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-clamp-equation-implements-the-reference-index-for-every-defined-argument
  (implies (unsigned-byte-p 64 operand)
    (equal (svexlist-eval *s03-exp-index-expression* (list (cons "arg0" operand)))
           (list (s03-exp-index-of-signed-word operand))))
  :rule-classes nil))

(local (defthmd s03-the-core-exponential-address-is-a-thirteen-bit-index-in-the-inclusive-fitted-range
  (implies (unsigned-byte-p 64 operand)
    (and (unsigned-byte-p 13 (s03-exp-index-of-signed-word operand))
         (<= (s03-exp-index-of-signed-word operand) 4096)))
  :hints (("Goal"
           :in-theory (enable s03-exp-index-of-signed-word unsigned-byte-p integer-range-p min max)))))

(defthm stories260k-fit03-the-physical-exponential-index-is-the-fitted-clamp-of-the-measured-signed-operand
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (operand (s03-head-contact "arg0" pre))
       (index (s03-exp-index-of-signed-word operand)))
    (implies (unsigned-byte-p 64 operand)
      (and (equal (s03-head-contact "exp_index" pre) index)
           (unsigned-byte-p 13 index) (<= index 4096))))
  :hints (("Goal"
           :use (s03-the-actual-exponential-address-is-the-compiled-argument-clamp
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals '("arg0")) (inputs *s03-exp-index-operand-paths*)
                            (outputs *s03-exp-index-output-paths*) (expressions *s03-exp-index-expression*))
                 (:instance s03-the-clamp-equation-implements-the-reference-index-for-every-defined-argument
                            (operand (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-the-core-exponential-address-is-a-thirteen-bit-index-in-the-inclusive-fitted-range
                            (operand (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) pairlis$ car-cons cdr-cons
                                        cons-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
