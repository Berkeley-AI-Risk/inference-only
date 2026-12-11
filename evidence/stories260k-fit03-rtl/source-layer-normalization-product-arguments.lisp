(in-package "SV")
(include-book "source-layer-normalization-issue-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-product-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-layer-product-argument-outputs-are-the-actual-issue-contacts
  (equal (s03-measured-paths (s260-operand-outputs) pre)
         (list (s03-head-contact "arg0" pre) (s03-head-contact "arg1" pre)
               (s03-head-contact "arg2" pre) (s03-head-contact "arg3" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs))
                           (svex-env-lookup))))))

(local (defthmd s03-a-signed-forty-seven-bit-layer-scalar-also-fits-in-forty-eight-bits
  (implies (signed-byte-p 47 sum) (signed-byte-p 48 sum))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))

(local (defthmd s03-encoding-a-layer-result-to-the-full-scalar-width-needs-no-further-crop
  (equal (4vec-concat 64 (loghead 64 acc) 0) (loghead 64 acc))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-identity)))))

(local (defthmd s03-a-layer-issue-word-encoded-in-sixty-four-bits-fits-the-physical-port
  (unsigned-byte-p 64 (loghead 64 value))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(defthm stories260k-fit03-each-layer-rms-product-issue-carries-encoded-reference-operands
  (b* (((mv & pre &) (s03-work-edge env))
       (pc (s03-head-contact "pc" pre))
       (role (s03-layer-normalization-argument-role pc))
       ((list op lhs rhs addend) (s03-normalization-product-reference-inputs role x gain sum acc)))
    (implies (and (member-equal pc '(3 4 6 7 60 61 63 64))
                  (s03-normalization-product-fetched-operands-p role pre x gain sum acc))
      (and (s03-wide-reference-operands-fit-p op lhs rhs addend)
           (s03-wide-product-argument-words-p pre op (loghead 64 lhs) (loghead 64 rhs) (loghead 64 addend)))))
  :hints (("Goal"
           :use (stories260k-fit03-layer-square-bias-root-and-gain-issue-ports-carry-the-physical-signed-operands
                 (:instance s03-the-layer-product-argument-outputs-are-the-actual-issue-contacts
                            (pre (mv-nth 1 (s03-work-edge env))))
                 s03-a-signed-forty-seven-bit-layer-scalar-also-fits-in-forty-eight-bits
                 s03-encoding-a-layer-result-to-the-full-scalar-width-needs-no-further-crop
                 (:instance stories260k-fit03-final-normalization-issue-sign-extension-recovers-a-fitting-reference-operand
                            (width 48) (value sum))
                 (:instance stories260k-fit03-final-normalization-issue-sign-extension-recovers-a-fitting-reference-operand
                            (width 16) (value x))
                 (:instance stories260k-fit03-final-normalization-issue-sign-extension-recovers-a-fitting-reference-operand
                            (width 10) (value gain)))
           :in-theory (union-theories '((:e s03-layer-normalization-argument-role)
                                        s03-normalization-product-reference-inputs s03-normalization-product-fetched-operands-p
                                        s03-final-normalization-port-argument-words s03-wide-reference-operands-fit-p
                                        s03-wide-product-argument-words-p member-equal signed-byte-p integer-range-p
                                        car-cons cdr-cons cons-equal s03-a-layer-issue-word-encoded-in-sixty-four-bits-fits-the-physical-port
                                        (:e posp) (:e expt) (:e <) (:e loghead) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
