(in-package "ACL2")
(include-book "model-ranges/model-ranges" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "centaur/bitops/ihsext-basics" :dir :system)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-a-reference-square-row-adds-the-signed-square-to-the-current-sum
  (implies (and (integerp sum) (integerp x))
    (and (equal (s14-m1-op :mac sum x x) (+ sum (* x x)))
         (equal (tp-value :mac (list (list nil sum) (list nil x) (list nil x)))
                (s14-m1-op :mac sum x x))))
  :hints (("Goal" :in-theory (enable s14-m1-op tp-value))))

(local (defthmd s03-a-single-a16-square-raises-the-accumulator-by-at-most-one-lane-budget
  (implies (and (natp sum) (signed-byte-p 16 x))
    (s14-integer-between (s14-m1-op :mac sum x x) sum (+ sum 1073741824)))
  :hints (("Goal"
           :use ((:instance s14-rms-scan-suffix-bound (xs (list x)) (ss sum)))
           :in-theory (e/d (s14-rms-scan s14-a16-listp len) (s14-m1-op signed-byte-p))
           :do-not-induct t))))

(defthm stories260k-fit03-each-of-the-64-reference-square-steps-fits-the-physical-accumulator-with-no-truncation
  (let ((updated (s14-m1-op :mac sum x x)))
    (implies (and (unsigned-byte-p 6 lane) (signed-byte-p 16 x)
                  (s14-integer-between sum 0 (* lane 1073741824)))
      (and (signed-byte-p 47 sum) (signed-byte-p 48 sum)
           (unsigned-byte-p 48 sum) (equal (loghead 48 sum) sum)
           (s14-integer-between updated 0 (* (1+ lane) 1073741824))
           (signed-byte-p 47 updated) (unsigned-byte-p 48 updated)
           (equal (loghead 48 updated) updated))))
  :hints (("Goal"
           :use s03-a-single-a16-square-raises-the-accumulator-by-at-most-one-lane-budget
           :in-theory (e/d (s14-integer-between unsigned-byte-p signed-byte-p integer-range-p
                           bitops::loghead-identity)
                           (s14-m1-op (:e s14-m1-op)))
           :do-not-induct t))
  :rule-classes nil)
