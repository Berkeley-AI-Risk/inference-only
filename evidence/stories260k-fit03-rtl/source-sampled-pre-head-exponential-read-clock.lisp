(in-package "SV")
(include-book "source-sampled-pre-head-exponential-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-indexed-reference-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-physical-exponential-read-is-the-effect-of-the-corresponding-reference-clock
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       (request-env (s03-source-edge-environment fetched request-pin common))
       ((mv & request response) (s03-work-edge request-env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair request-env request response))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       (owner (acl2::tp-get :owner sampled-next)))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0))
      (equal (s260-effect-rows :read owner (last (s260-rom-rows observed-pre observed-post)))
             (mv-nth 1 (acl2::ts-core-clock rom sampled-next)))))
  :hints (("Goal"
           :use ((:instance s03-a-released-exponential-clock-has-quiet-fault-checks-if-its-issue-response-is-healthy
                            (age 0) (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-before-exponential-retirement-a-fault-free-clock-keeps-the-current-transaction-ready
                            (age 0) (pin fetch-pin) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-released-exponential-clock-observes-the-indexed-read-of-the-sampled-transaction
                            (owner (acl2::tp-get :owner (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))))
                 (:instance s03-the-aligned-sampled-reference-wait-clock-reports-the-indexed-rom-read
                            (rom (acl2::stories260k-fixed-rom))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                              prior fetch-pin (s260-source-configuration)))))
                            (sampled (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))
                            (greedy (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy)))
                            (shadow (car (acl2::m5d-cache-shadow-step
                                           (acl2::stories260k-fixed-rom) greedy shadow dirty)))
                            (dirty (cadr (acl2::m5d-cache-shadow-step
                                           (acl2::stories260k-fixed-rom) greedy shadow dirty)))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal (:e equal) (:e <) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
