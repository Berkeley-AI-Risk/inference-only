(in-package "SV")
(include-book "source-sampled-pre-head-exponential-read-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wait-core-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-released-exponential-wait-clock-matches-the-complete-reference-core-effect
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv & request &) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       (owner (acl2::tp-get :owner sampled-next)))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0))
      (equal (mv-nth 1 (s03-observed-core-edge fetched request-pin owner earlier-reads))
             (mv-nth 1 (acl2::ts-core-clock rom sampled-next)))))
  :hints (("Goal"
           :use (s03-the-physical-exponential-read-is-the-effect-of-the-corresponding-reference-clock
                 s03-the-released-exponential-request-clock-carries-the-original-sampled-argument
                 (:instance s03-a-released-exponential-clock-has-quiet-fault-checks-if-its-issue-response-is-healthy
                            (age 0) (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 0) (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-a-released-noniterative-pre-head-clock-keeps-both-engine-observations-idle
                            (age 0) (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-the-released-noniterative-wait-clock-emits-only-the-indexed-rom-read
                            (pin request-pin)
                            (owner (acl2::tp-get :owner (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled))))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                              prior fetch-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons
                                          (:e equal) (:e <) (:e zp) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
