(in-package "SV")
(include-book "source-sampled-parked-reply-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-commit-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-parked-reply-core-observation-supplies-the-physical-idle-cache-guard
  (let* ((common (s260-source-configuration))
         (env (s03-source-edge-environment prior pins common))
         (pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (car pins) 1) (acl2::tp-get :tx reference)
                  (s03-sampled-parked-command-state-p prior ghost reference cursor))
      (equal (s03-head-contact "busy" pre) 0)))
  :hints (("Goal"
           :use (stories260k-fit03-the-related-parked-reply-clock-observes-idle-engines-and-disables-all-command-and-write-strobes
                 (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-measured-paths s03-head-contact s260-pin
                                        car-cons cdr-cons cons-equal (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (source '(mv-nth 0 (s03-observe-sampled-source-edge prior pins edge ghost)))
       (reference-next '(mv-nth 0 (acl2::ts-cycle pins edge rom reference)))
       (cache '(nfix (acl2::tp-get :cached reference)))
       (ram '(acl2::tp-get :ram reference)))
    `(defthmd stories260k-fit03-a-released-related-reply-clock-preserves-the-ready-cache-for-the-next-request
       (implies (and (equal (car pins) 1) (acl2::tp-get :tx reference)
                     (s03-sampled-parked-command-state-p prior ghost reference cursor)
                     (s03-sampled-ready-cache-state-p prior reference rom))
         (s03-sampled-ready-cache-state-p ,source ,reference-next rom))
       :hints (("Goal"
                :use (s03-the-parked-reply-core-observation-supplies-the-physical-idle-cache-guard
                      (:instance s03-a-parked-source-clock-preserves-all-previously-required-cache-bits
                                 (pin pins) (ram ,ram) (cursor (list 1 0 0 0 0 0 0 0 ,cache ,cache)))
                      s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                      (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (common ,common))
                      ,@(loop$ for field in '(:ram :tape :cached) collect
                         `(:instance s03-a-transmitting-reference-clock-advances-only-the-uarts-and-emits-no-work
                                     (field ,field))))
                :in-theory (union-theories '(s03-sampled-ready-cache-state-p s03-idle-cache-matches-reference-p
                                             s03-trained-work-edge acl2::m5d-idle-numerical-p (:e member-equal) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
