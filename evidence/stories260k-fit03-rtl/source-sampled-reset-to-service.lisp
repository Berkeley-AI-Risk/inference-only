(in-package "SV")
(include-book "source-sampled-reset-parked-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-exponential-live-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-history-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-restartable-sampled-service-p (source ghost reference cursor rom)
  (and (s03-sampled-parked-service-matches-p source ghost reference cursor rom)
       (s03-saved-exponential-response-is-safe-p source)))

(defthmd stories260k-fit03-the-actual-reset-pin-matches-and-establishes-the-restartable-sampled-service
  (b* ((pin (list 0 rx))
       ((mv source & owner) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv sampled & &) (acl2::ts-cycle pin edge rom reference)))
    (and (s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost rom reference)
         (s03-restartable-sampled-service-p source owner sampled nil rom)))
  :hints (("Goal"
           :use (stories260k-fit03-an-asserted-reset-establishes-the-matched-parked-service-invariant
                 stories260k-fit03-an-asserted-reset-establishes-the-saved-exponential-response-invariant
                 (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                            (pins (list 0 rx)))
                 (:instance s03-a-reset-pin-starts-a-new-matching-history-from-its-actual-saved-successor (after nil)))
           :expand ((:free (source at owner sampled)
                      (s03-source-and-reference-clocks-agree-p nil source at owner rom sampled)))
           :in-theory (union-theories '(s03-restartable-sampled-service-p (:e endp)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
