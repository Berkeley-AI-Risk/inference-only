(in-package "SV")
(include-book "source-sampled-pre-head-exponential-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-operand"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-release"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (pins '(list fetch-pin wait-pin issue-pin))
       (fetch `(s03-work-edge (s03-source-edge-environment prior fetch-pin ,common)))
       (fetched `(mv-nth 0 ,fetch))
       (wait-env `(s03-source-edge-environment ,fetched wait-pin ,common))
       (wait `(s03-work-edge ,wait-env))
       (waited `(mv-nth 0 ,wait))
       (issue `(s03-work-edge (s03-source-edge-environment ,waited issue-pin ,common)))
       (issued `(mv-nth 0 ,issue))
       (at-start '(list 1 0 pc 0 i j k ell pos limit))
       (at-wait '(list 1 0 pc 1 i j k ell pos limit))
       (at-issue '(list 1 0 pc 2 i j k ell pos limit))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame ,at-start tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled))))
    `(progn
       (local (defthmd s03-the-related-lookup-fetch-and-wait-advance-the-physical-cursor-to-the-issue-age
         (implies (and ,@base)
           (and (s14-progress-domain ,at-wait) (equal (s03-pre-head-saved-cursor ,fetched) ,at-wait)
                (s14-progress-domain ,at-issue) (equal (s03-pre-head-saved-cursor ,waited) ,at-issue)))
         :hints (("Goal"
                  :use (stories260k-fit03-three-released-intake-and-issue-pins-measure-no-physical-cancel
                        (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                                   (pin fetch-pin) (common ,common) (age 0))
                        (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                                   (prior ,fetched) (pin wait-pin) (common ,common) (age 1)))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p car-cons cdr-cons
                                               (:e member-equal) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-pre-head-wait-clock-only-requests-a-defined-exponential-input
         (implies (and ,@base)
           (or (equal (car (s03-physical-exp-input-values ,wait-env)) 0)
               (and (equal (car (s03-physical-exp-input-values ,wait-env)) 1)
                    (unsigned-byte-p 64 (s03-head-contact "arg0" (mv-nth 1 ,wait))))))
         :hints (("Goal"
                  :use (stories260k-fit03-three-released-intake-and-issue-pins-measure-no-physical-cancel
                        s03-the-related-lookup-fetch-and-wait-advance-the-physical-cursor-to-the-issue-age
                        (:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                                   (prior ,fetched) (pin wait-pin) (age 1) (common ,common))
                        (:instance s03-the-released-exponential-request-clock-carries-the-original-sampled-argument
                                   (request-pin wait-pin)))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-related-pre-head-intake-and-issue-preserve-the-physical-exponential-response-invariant
         (implies (and ,@base (s03-saved-exponential-response-is-safe-p prior))
           (and (s03-saved-exponential-response-is-safe-p ,fetched)
                (s03-saved-exponential-response-is-safe-p ,waited)
                (s03-saved-exponential-response-is-safe-p ,issued)))
         :hints (("Goal"
                  :use (stories260k-fit03-three-released-intake-and-issue-pins-measure-no-physical-cancel
                        s03-the-related-lookup-fetch-and-wait-advance-the-physical-cursor-to-the-issue-age
                        s03-the-related-pre-head-wait-clock-only-requests-a-defined-exponential-input
                        (:instance stories260k-fit03-a-released-pre-head-clock-outside-the-two-lookup-requests-keeps-the-exponential-response-safe
                                   (pin fetch-pin) (age 0))
                        (:instance stories260k-fit03-a-released-exponential-clock-preserves-the-saved-response-invariant
                                   (prior ,fetched) (pin wait-pin))
                        (:instance stories260k-fit03-a-released-pre-head-clock-outside-the-two-lookup-requests-keeps-the-exponential-response-safe
                                   (prior ,waited) (pin issue-pin) (age 2)))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-trained-work-edge
                                               car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
