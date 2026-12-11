(in-package "SV")
(include-book "source-sampled-pre-head-exponential-age-two"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-a-released-exponential-slot-retires-its-exact-sampled-reference-value
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv requested request &) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment requested issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       ((mv & retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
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
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (equal (len hold-pins) 4) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) value))))
  :hints (("Goal"
           :use (s03-the-matched-released-exponential-issue-receives-the-exact-safe-reference-response
                 (:instance s03-a-released-exponential-slot-retires-the-exact-word-of-its-healthy-rom-response
                            (common (s260-source-configuration))
                            (value (cadddr (acl2::s03-sampled-decoded-transaction
                                            (acl2::stories260k-fixed-rom) sampled)))
                            (prior (mv-nth 0 (s03-work-edge
                                       (s03-source-edge-environment
                                        (mv-nth 0 (s03-work-edge
                                                  (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                        request-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories (theory 'minimal-theory) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
