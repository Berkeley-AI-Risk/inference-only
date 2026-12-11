(in-package "SV")
(include-book "source-sampled-step-working-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-exponential"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-accepted-step-launch-selects-the-released-zero-cancel-contact
  (implies (s03-idle-core-accepts-the-measured-launch-p pre)
    (equal (s03-head-contact "cancel" pre) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-idle-core-accepts-the-measured-launch-p s03-head-contact
                                        s03-measured-paths cons-equal car-cons cdr-cons
                                        (:e s260-child-paths) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-related-step-launch-preserves-the-safe-exponential-response-in-the-actual-rtl-successor
  (let ((rom (acl2::stories260k-fixed-rom))
        (next (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))))
    (implies (and (s03-related-step-launch-entry-p prior ghost reference cursor rom)
                  (equal (car pin) 1) (bitp (cadr pin))
                  (acl2::s03-sampled-reference-receives-step-p reference)
                  (s03-saved-exponential-response-is-safe-p prior))
      (s03-saved-exponential-response-is-safe-p next)))
  :hints (("Goal"
           :use (s03-the-related-accepted-step-derives-the-actual-physical-launch-pins
                 stories260k-fit03-the-parked-core-keeps-the-saved-exponential-response-invariant-on-released-service-clocks
                 (:instance s03-the-accepted-step-launch-selects-the-released-zero-cancel-contact
                            (pre (mv-nth 1 (s03-work-edge
                                   (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin)))
           :in-theory (union-theories '(s03-related-step-launch-entry-p s03-sampled-parked-command-state-p (:e bitp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
