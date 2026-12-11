(in-package "SV")
(include-book "source-sampled-pre-head-exponential-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-age-two"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-exponential-prefix-after-issue-needs-no-new-response
  (implies (and (integerp age) (< 2 age))
    (s03-exponential-healthy-issue-prefix-p pins prior common age))
  :hints (("Goal"
           :induct (s03-exponential-healthy-issue-prefix-p pins prior common age)
           :in-theory (enable s03-exponential-healthy-issue-prefix-p)))))

(local (defthmd s03-the-three-exponential-intake-and-issue-edges-prepend-to-the-hold-pins
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv requested request &) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment requested issue-pin common)))
       (pins (list* fetch-pin request-pin issue-pin hold-pins)))
    (and (equal (len pins) (+ 3 (len hold-pins)))
         (equal (s03-service-state-after-pins pins prior common)
                (s03-service-state-after-pins hold-pins issued common))
         (implies (and (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                       (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0)
                       (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                       (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common))
           (s03-released-uncancelled-core-pin-prefix-p pins prior common))
         (implies (and (equal (s03-head-contact "exp_valid" issue) 1)
                       (equal (s03-head-contact "exp_fault" issue) 0)
                       (equal (s03-head-contact "exp_range" issue) 0))
           (s03-exponential-healthy-issue-prefix-p pins prior common 0))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins fetch-pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins request-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                       request-pin common)))))
                 (:instance s03-an-exponential-prefix-after-issue-needs-no-new-response
                            (age 3) (pins hold-pins)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                        (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                        request-pin common)))
                                      issue-pin common))))))
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        s03-exponential-healthy-issue-prefix-p
                                        len endp car-cons cdr-cons acl2::associativity-of-+
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-matched-exponential-fetch-through-hold-keeps-the-sampled-reference-state-aligned
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv requested request &) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment requested issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (pins (list* fetch-pin request-pin issue-pin hold-pins))
       (frame (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty 0))
       (sampled-before (cadr frame)))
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
                  (equal (len hold-pins) 4) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common))
      (and (equal (car frame) held)
           (s03-sampled-pre-head-memory-matches-p held rom sampled-before (caddr frame) tail
                                                  (cadddr frame) (nth 4 frame) marks)
           (s03-all-marked-scalars-agree-p held (acl2::tp-get :ram sampled-before) marks)
           (equal (s03-pre-head-saved-cursor held) (list 1 0 pc 7 i j k ell pos limit))
           (equal (acl2::tp-get :plan sampled-before) (acl2::tp-get :plan sampled))
           (equal (acl2::tp-get :ram sampled-before) (acl2::tp-get :ram sampled))
           (equal (acl2::tp-get :tape sampled-before) (acl2::tp-get :tape sampled))
           (equal (acl2::s03-sampled-decoded-transaction rom sampled-before)
                  (acl2::s03-sampled-decoded-transaction rom sampled)))))
  :hints (("Goal"
           :use (s03-the-matched-released-exponential-issue-receives-the-exact-safe-reference-response
                 (:instance s03-the-three-exponential-intake-and-issue-edges-prepend-to-the-hold-pins
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-released-healthy-exponential-pre-retirement-prefix-preserves-the-sampled-transaction-and-memory-relation
                            (pins (list* fetch-pin request-pin issue-pin hold-pins))
                            (rom (acl2::stories260k-fixed-rom)) (age 0)))
           :in-theory (union-theories '((:e binary-+) (:e equal) (:e <) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
