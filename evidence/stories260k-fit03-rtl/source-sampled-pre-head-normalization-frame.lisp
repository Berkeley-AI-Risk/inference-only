(in-package "SV")
(include-book "source-sampled-pre-head-hold-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-normalization-marked-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-normalization-cache-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defun s03-pre-head-frame-next-marks (frame marks)
  (acl2::s03-reference-clock-scratch-marks
    (acl2::stories260k-fixed-rom) (cadddr frame) marks))

(defthmd stories260k-fit03-the-sampled-arithmetic-clock-keeps-the-marked-normalization-lanes-out-of-the-cache-differences
  (b* (((list prior & & sampled greedy shadow dirty) frame)
       (rom (acl2::stories260k-fixed-rom))
       (next (s03-sampled-hold-frame-step pin frame))
       (new-dirty (caddr (cddddr next))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (consp (acl2::tp-get :plan sampled))
                  (subsetp-equal dirty acl2::*m5d-head-writes*)
                  (acl2::s03-marked-normalization-lanes-are-clean-p marks dirty))
      (and (subsetp-equal new-dirty acl2::*m5d-head-writes*)
           (acl2::s03-marked-normalization-lanes-are-clean-p
             (s03-pre-head-frame-next-marks frame marks) new-dirty))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-marked-normalization-lanes-are-clean-after-every-aligned-reference-clock
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::sampled (cadddr frame))
                            (acl2::greedy (car (cddddr frame))) (acl2::tail tail)
                            (acl2::shadow (cadr (cddddr frame))) (acl2::dirty (caddr (cddddr frame)))
                            (acl2::marks marks))
                 (:instance acl2::s03-a-core-clock-can-only-remove-keys-from-the-numerical-cache-disagreement-set
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::greedy (car (cddddr frame)))
                            (acl2::shadow (cadr (cddddr frame))) (acl2::dirty (caddr (cddddr frame)))))
           :in-theory (union-theories '(s03-sampled-hold-frame-step s03-sampled-pre-head-memory-matches-p
                                        s03-sampled-source-cursor-aligned-p s03-pre-head-frame-next-marks
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
