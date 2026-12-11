(in-package "ACL2")
(include-book "reference-sampled-head-ordered-work"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reference-head-partial-dot-fits-p (column dot)
  (and (natp column) (<= column 64) (integerp dot)
       (<= (- (* 33554432 column)) dot) (<= dot (* 33554432 column))))

(local (defthmd s03-a-trained-signed-coefficient-times-a-signed-activation-fits-the-per-column-bound
  (implies (and (signed-byte-p 10 weight) (signed-byte-p 16 activation))
    (and (<= -33554432 (* weight activation)) (<= (* weight activation) 33554432)))
  :hints (("Goal" :cases ((< weight 0) (< activation 0))
           :nonlinearp t
           :in-theory (enable signed-byte-p integer-range-p)
           :do-not-induct t))))

(defthmd s03-the-zero-cleared-reference-logit-starts-the-partial-dot-bound
  (s03-reference-head-partial-dot-fits-p 0 0)
  :hints (("Goal" :in-theory (enable s03-reference-head-partial-dot-fits-p))))

(defthmd s03-a-tied-reference-mac-advances-the-partial-dot-bound-without-forty-bit-overflow
  (let ((next (+ dot (* weight activation))))
    (implies (and (s03-reference-head-partial-dot-fits-p column dot)
                  (< column 64) (signed-byte-p 10 weight) (signed-byte-p 16 activation))
      (and (s03-reference-head-partial-dot-fits-p (1+ column) next)
           (signed-byte-p 40 next))))
  :hints (("Goal"
           :use s03-a-trained-signed-coefficient-times-a-signed-activation-fits-the-per-column-bound
           :in-theory (enable s03-reference-head-partial-dot-fits-p signed-byte-p integer-range-p natp)
           :do-not-induct t)))
