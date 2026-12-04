(in-package "SV")
(include-book "native-iterative-divider-status" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-writeback-clock" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)

(defthmd s14-fitted-divider-request-denominator-is-the-writeback-sampled-operand
  (equal (s14-fitted-divider-request-denominator)
         (s14-iterative-request-denominator))
  :hints (("Goal"
    :in-theory (union-theories '(s14-fitted-divider-request-denominator
      s14-iterative-request-denominator) (theory 'minimal-theory)))))
