(in-package "SV")
(include-book "source-sampled-pre-head-exponential-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-clock-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-response-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-request"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-four-exponential-probes-are-their-named-core-contacts
  (equal (s03-measured-paths *s03-physical-exp-core-paths* sample)
         (list (s03-head-contact "exp_valid" sample) (s03-head-contact "exp_value" sample)
               (s03-head-contact "exp_fault" sample) (s03-head-contact "exp_range" sample)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) (:e endp)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-three-exponential-probes-are-their-named-core-contacts
  (equal (s03-measured-paths '(("core" . "exp_valid") ("core" . "exp_value") ("core" . "exp_fault")) sample)
         (list (s03-head-contact "exp_valid" sample) (s03-head-contact "exp_value" sample)
               (s03-head-contact "exp_fault" sample)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) (:e endp)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-consecutive-released-exponential-contacts-agree
  (b* (((mv next & post) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv & subsequent &) (s03-work-edge (s03-source-edge-environment next next-pin common))))
    (implies (and (equal (car pin) 1) (equal (car next-pin) 1))
      (and (equal (s03-head-contact "exp_valid" subsequent) (s03-head-contact "exp_valid" post))
           (equal (s03-head-contact "exp_value" subsequent) (s03-head-contact "exp_value" post))
           (equal (s03-head-contact "exp_fault" subsequent) (s03-head-contact "exp_fault" post))
           (equal (s03-head-contact "exp_range" subsequent) (s03-head-contact "exp_range" post))
           (equal (s03-exponential-response-safe-p subsequent) (s03-exponential-response-safe-p post)))))
  :hints (("Goal"
           :use ((:instance s03-the-exponential-response-measured-after-an-edge-is-the-next-clock-response
                            (pins pin) (next-pins next-pin)))
           :in-theory (union-theories '(s03-the-four-exponential-probes-are-their-named-core-contacts
                                        s03-exponential-response-safe-p cons-equal)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-released-exponential-fetch-leaves-a-safe-response-for-request
  (b* ((env (s03-source-edge-environment prior fetch-pin common))
       ((mv fetched fetch &) (s03-work-edge env))
       ((mv & request &) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit)))
    (implies (and (member-equal pc '(48 76)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (s03-exponential-response-safe-p fetch) (equal (car request-pin) 1))
      (s03-exponential-response-safe-p request)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                            (pins fetch-pin))
                 (:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                            (pin fetch-pin) (age 0))
                 (:instance s03-a-released-no-request-clock-leaves-the-exponential-response-idle-and-safe
                            (env (s03-source-edge-environment prior fetch-pin common)))
                 (:instance s03-consecutive-released-exponential-contacts-agree
                            (pin fetch-pin) (next-pin request-pin)))
           :in-theory (union-theories '(member-equal bitp (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-matched-exponential-request-advances-to-age-two-with-a-safe-response
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment fetched request-pin common))
       ((mv requested request post) (s03-work-edge env))
       (cursor (list 1 0 pc 1 i j k ell pos limit))
       (ready (list 1 0 pc 2 i j k ell pos limit)))
    (implies (and (member-equal pc '(48 76)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor fetched) cursor)
                  (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0)
                  (unsigned-byte-p 64 (s03-head-contact "arg0" request))
                  (s03-exponential-response-safe-p request))
      (and (s03-exponential-response-safe-p post)
           (equal (s03-pre-head-saved-cursor requested) ready)
           (s14-progress-domain ready))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                            (prior fetched) (pins request-pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                            (prior fetched) (pin request-pin) (age 1) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (prior fetched) (pin request-pin) (age 1) (common (s260-source-configuration)))
                 (:instance s03-a-released-in-range-configured-exponential-request-preserves-response-safety
                            (prior fetched) (pins request-pin)))
           :in-theory (union-theories '(member-equal bitp (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-matched-released-exponential-issue-receives-the-exact-safe-reference-response
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv requested request &) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment requested issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (ready (list 1 0 pc 2 i j k ell pos limit))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (s03-exponential-response-safe-p fetch)
                  (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0)
                  (equal (car issue-pin) 1))
      (and (s14-progress-domain ready) (equal (s03-pre-head-saved-cursor requested) ready)
           (equal (s03-head-contact "exp_valid" issue) 1)
           (equal (s03-head-contact "exp_value" issue) value) (unsigned-byte-p 31 value)
           (equal (s03-head-contact "exp_fault" issue) 0)
           (equal (s03-head-contact "exp_range" issue) 0))))
  :hints (("Goal"
           :use (s03-the-released-exponential-request-clock-carries-the-original-sampled-argument
                 stories260k-fit03-the-released-exponential-intake-and-request-produce-the-active-sampled-reference-word
                 (:instance s03-the-released-exponential-fetch-leaves-a-safe-response-for-request
                            (common (s260-source-configuration)))
                 (:instance s03-a-matched-exponential-request-advances-to-age-two-with-a-safe-response
                            (fetched (mv-nth 0 (s03-work-edge
                                       (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-consecutive-released-exponential-contacts-agree
                            (pin request-pin) (next-pin issue-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge
                                       (s03-source-edge-environment prior fetch-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '(cons-equal s260-exp-encoded-word-p s03-exponential-response-safe-p
                                          s03-the-three-exponential-probes-are-their-named-core-contacts)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
