(in-package "ACL2")
(include-book "model-ranges/model-ranges" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "centaur/bitops/ihsext-basics" :dir :system)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm stories260k-fit03-the-reference-biased-square-sum-fits-the-physical-root-input-with-no-truncation
  (let ((radicand (s14-m1-op :mac 10737 sum 256)))
    (implies (s14-integer-between sum 0 68719476736)
      (and (signed-byte-p 47 sum) (unsigned-byte-p 48 sum) (equal (loghead 48 sum) sum)
           (equal radicand (+ 10737 (* 256 sum)))
           (equal (tp-value :mac (list (list nil 10737) (list nil sum) (list nil 256))) radicand)
           (posp radicand) (unsigned-byte-p 45 radicand) (equal (loghead 48 radicand) radicand))))
  :hints (("Goal"
           :in-theory (enable s14-m1-op tp-value s14-integer-between posp
                              unsigned-byte-p signed-byte-p integer-range-p bitops::loghead-identity)
           :do-not-induct t))
  :rule-classes nil)
