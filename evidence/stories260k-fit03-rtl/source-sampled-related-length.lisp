(in-package "SV")
(include-book "source-sampled-reset-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-saved-counter-vector-projects-the-length-and-cache-contacts
  (and (equal (nth 6 (s03-measured-paths *s03-parser-and-counter-paths* pre))
              (svex-env-lookup "length" pre))
       (equal (nth 7 (s03-measured-paths *s03-parser-and-counter-paths* pre))
              (svex-env-lookup "cached" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths nth car-cons cdr-cons
                                        (:e svar) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-actual-tape-and-cache-length-contacts-read-the-related-reference-counts
  (let ((pre (mv-nth 1 (s03-trained-work-edge prior pins))))
    (implies (s03-service-command-state-matches-reference-p prior reference)
      (and (equal (svex-env-lookup "length" pre) (len (acl2::tp-get :tape reference)))
           (equal (svex-env-lookup "cached" pre) (nfix (acl2::tp-get :cached reference))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-parser-and-counter-paths*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-saved-counter-vector-projects-the-length-and-cache-contacts
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-trained-work-edge s03-service-command-state-matches-reference-p
                                        (:e s03-known-measured-paths-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
