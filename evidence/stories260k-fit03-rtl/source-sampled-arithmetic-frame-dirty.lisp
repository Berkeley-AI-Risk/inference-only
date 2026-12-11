(in-package "SV")
(include-book "source-sampled-pre-head-hold-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-normalization-cache-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-an-arithmetic-frame-clock-only-removes-numerical-cache-disagreements
  (implies (subsetp-equal (caddr (cddddr frame)) acl2::*m5d-head-writes*)
    (subsetp-equal (caddr (cddddr (s03-sampled-hold-frame-step pin frame))) acl2::*m5d-head-writes*))
  :hints (("Goal"
           :use ((:instance acl2::s03-a-core-clock-can-only-remove-keys-from-the-numerical-cache-disagreement-set
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::greedy (car (cddddr frame)))
                            (acl2::shadow (cadr (cddddr frame))) (acl2::dirty (caddr (cddddr frame)))))
           :in-theory (union-theories '(s03-sampled-hold-frame-step car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-physical-arithmetic-pin-prefixes-preserve-the-numerical-cache-disagreement-bound
  (implies (subsetp-equal (caddr (cddddr frame)) acl2::*m5d-head-writes*)
    (subsetp-equal
      (caddr (cddddr (s03-sampled-hold-frame-after-pins pins frame))) acl2::*m5d-head-writes*))
  :hints (("Goal"
           :induct (s03-sampled-hold-frame-after-pins pins frame)
           :in-theory (union-theories '(s03-sampled-hold-frame-after-pins
                                        (:induction s03-sampled-hold-frame-after-pins)
                                        s03-an-arithmetic-frame-clock-only-removes-numerical-cache-disagreements)
                                      (theory 'minimal-theory)))))
