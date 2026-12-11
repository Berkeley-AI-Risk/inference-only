(in-package "SV")
(include-book "source-sampled-head-live-observer-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-working-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-related-live-head-reports-the-busy-bit-of-the-working-core
  (implies (s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
    (equal (car (s03-pre-head-saved-cursor prior)) 1))
  :hints (("Goal"
           :use s03-the-physical-head-cursor-is-the-six-clock-fields-of-the-saved-working-cursor
           :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-synchronized-head-clocks-p
                                        s03-head-live-cursor-p car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-done-field-in-the-packet-header-is-the-measured-service-done-pin
  (implies (s03-physical-packet-header-state-p pre partial wait length core sampler finished winner)
    (equal (s260-pin "done" pre) finished))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths
                                        s260-pin car-cons cdr-cons (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-related-live-head-clocks-supply-the-physical-parser-header-even-on-clear
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (configured (mv-nth 1 (s03-configured-source-edge prior pin common)))
       (partial (acl2::tp-get :partial reference))
       (wait (nth 9 (s03-measured-paths *s03-packet-inputs* configured)))
       (length (len (acl2::tp-get :tape reference))))
    (implies (and (s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
                  (equal (car pin) 1))
      (and (s03-physical-packet-header-state-p configured partial wait length 1 0 (s260-pin "done" pre) 0)
           (implies (equal (cadr partial) 3) (equal wait (acl2::tp-get :wait reference))))))
  :hints (("Goal"
           :use (s03-a-related-live-head-reports-the-busy-bit-of-the-working-core
                 (:instance stories260k-fit03-the-released-working-clock-derives-its-parser-header-from-related-saved-state
                            (sampled reference))
                 (:instance s03-the-done-field-in-the-packet-header-is-the-measured-service-done-pin
                            (pre (mv-nth 1 (s03-configured-source-edge prior pin (s260-source-configuration))))
                            (partial (acl2::tp-get :partial reference))
                            (wait (nth 9 (s03-measured-paths *s03-packet-inputs*
                                           (mv-nth 1 (s03-configured-source-edge prior pin (s260-source-configuration))))))
                            (length (len (acl2::tp-get :tape reference))) (core 1)
                            (sampler 0) (finished 0) (winner 0))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("done")) (env (s03-source-edge-environment prior pin (s260-source-configuration)))))
           :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-head-command-state-p
                                        acl2::s03-reference-settings-deadline-p
                                        s03-configured-source-edge s03-measured-paths s260-pin
                                        unsigned-byte-p integer-range-p car-cons cdr-cons cons-equal
                                        (:type-prescription len) (:e endp) (:e svar) (:e equal) (:e expt)
                                        (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
