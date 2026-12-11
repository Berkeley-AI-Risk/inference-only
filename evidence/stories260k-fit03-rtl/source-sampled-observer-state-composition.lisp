(in-package "SV")
(include-book "source-sampled-history-prefix-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-observer-state-from-consecutive-pin-histories-is-the-composed-successor
  (b* (((list next at owner sampled)
        (s03-source-and-reference-state-after-clocks prefix prior edge ghost rom reference)))
    (equal (s03-source-and-reference-state-after-clocks (append prefix suffix) prior edge ghost rom reference)
           (s03-source-and-reference-state-after-clocks suffix next at owner rom sampled)))
  :hints (("Goal"
           :induct (s03-source-and-reference-state-after-clocks prefix prior edge ghost rom reference)
           :in-theory (union-theories '(s03-source-and-reference-state-after-clocks binary-append
                                        endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
