(in-package "SV")
(include-book "source-final-normalization-issue-recipes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-product-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-normalization-product-reference-inputs (pc x gain sum acc)
  (case pc
    (91 (list 6 sum x x))
    (92 (list 6 10737 sum 256))
    (94 (list 5 x gain 0))
    (95 (list 5 acc 512 0))
    (otherwise nil)))

(defund s03-normalization-product-fetched-operands-p (pc pre x gain sum acc)
  (case pc
    (91 (and (signed-byte-p 48 sum) (signed-byte-p 16 x)
             (equal (s03-head-contact "ss_operand" pre) (loghead 48 sum))
             (equal (s03-head-contact "x_q" pre) (loghead 16 x))))
    (92 (and (signed-byte-p 47 sum)
             (equal (s03-head-contact "ss_operand" pre) (loghead 48 sum))))
    (94 (and (signed-byte-p 16 x) (signed-byte-p 10 gain)
             (equal (s03-head-contact "x_q" pre) (loghead 16 x))
             (equal (s03-head-contact "weight_q" pre) (loghead 10 gain))))
    (95 (and (signed-byte-p 47 acc)
             (equal (s03-head-contact "a_operand" pre) (loghead 64 acc))))
    (otherwise nil)))

(local (defthmd s03-the-four-physical-argument-outputs-are-the-same-as-the-four-issue-contacts
  (equal (s03-measured-paths (s260-operand-outputs) pre)
         (list (s03-head-contact "arg0" pre) (s03-head-contact "arg1" pre)
               (s03-head-contact "arg2" pre) (s03-head-contact "arg3" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs))
                           (svex-env-lookup))))))

(local (defthmd s03-the-fitted-normalization-scalar-can-be-widened-from-forty-seven-bits
  (implies (signed-byte-p 47 sum) (signed-byte-p 48 sum))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))

(local (defthmd s03-the-full-width-scalar-operand-has-already-been-cropped-to-the-issue-width
  (equal (4vec-concat 64 (loghead 64 acc) 0) (loghead 64 acc))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-identity)))))

(local (defthmd s03-any-encoded-64-bit-issue-word-fits-its-physical-bus
  (unsigned-byte-p 64 (loghead 64 value))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(defthm stories260k-fit03-the-final-square-bias-and-gain-issue-buses-supply-fitted-reference-product-operands
  (b* (((mv & pre &) (s03-work-edge env))
       (pc (s03-head-contact "pc" pre))
       ((list op lhs rhs addend) (s03-normalization-product-reference-inputs pc x gain sum acc)))
    (implies (s03-normalization-product-fetched-operands-p pc pre x gain sum acc)
      (and (s03-wide-reference-operands-fit-p op lhs rhs addend)
           (s03-wide-product-argument-words-p pre op (loghead 64 lhs) (loghead 64 rhs) (loghead 64 addend)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-final-square-bias-root-and-gain-recipes-drive-the-actual-issue-arguments
                 (:instance s03-the-four-physical-argument-outputs-are-the-same-as-the-four-issue-contacts
                            (pre (mv-nth 1 (s03-work-edge env))))
                 s03-the-fitted-normalization-scalar-can-be-widened-from-forty-seven-bits
                 s03-the-full-width-scalar-operand-has-already-been-cropped-to-the-issue-width
                 (:instance stories260k-fit03-final-normalization-issue-sign-extension-recovers-a-fitting-reference-operand
                            (width 48) (value sum))
                 (:instance stories260k-fit03-final-normalization-issue-sign-extension-recovers-a-fitting-reference-operand
                            (width 16) (value x))
                 (:instance stories260k-fit03-final-normalization-issue-sign-extension-recovers-a-fitting-reference-operand
                            (width 10) (value gain)))
           :cases ((equal (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))) 91)
                   (equal (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))) 92)
                   (equal (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))) 94)
                   (equal (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))) 95))
           :in-theory (union-theories '(s03-normalization-product-reference-inputs s03-normalization-product-fetched-operands-p
                                        s03-final-normalization-port-argument-words s03-wide-reference-operands-fit-p
                                        s03-wide-product-argument-words-p member-equal signed-byte-p integer-range-p
                                        car-cons cdr-cons cons-equal s03-any-encoded-64-bit-issue-word-fits-its-physical-bus
                                        (:e posp) (:e expt) (:e <) (:e loghead) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
