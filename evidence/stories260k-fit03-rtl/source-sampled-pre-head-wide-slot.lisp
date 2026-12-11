(in-package "SV")
(include-book "source-sampled-pre-head-wide-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-wide-slot-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-first-wide-work-pin-provides-a-released-issue-edge
  (b* (((mv & issue &) (s03-work-edge (s03-source-edge-environment waited (car work-pins) common))))
    (implies (and (consp work-pins)
                  (s03-released-uncancelled-core-pin-prefix-p work-pins waited common))
      (and (equal (caar work-pins) 1)
           (equal (s03-head-contact "cancel" issue) 0))))
  :hints (("Goal"
           :use ((:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (prior waited) (pins work-pins)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-wide-pre-head-slot-retires-its-exact-sampled-reference-value
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (held (s03-service-state-after-pins work-pins waited common))
       ((mv & retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (member-equal code '(5 6 7)) (not (s03-pre-head-projection-site-p pc))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (consp work-pins) (true-listp work-pins) (equal (len work-pins) 5)
                  (s03-released-uncancelled-core-pin-prefix-p work-pins waited common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) (loghead 64 (cadddr tx))))))
  :hints (("Goal"
           :use ((:instance s03-the-first-wide-work-pin-provides-a-released-issue-edge
                            (common (s260-source-configuration))
                            (waited (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge
                                                  (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                       wait-pin (s260-source-configuration))))))
                 (:instance stories260k-fit03-every-numbered-sampled-wide-product-operand-fits-and-matches-its-physical-issue
                            (arg 0) (issue-pin (car work-pins)))
                 (:instance stories260k-fit03-every-numbered-sampled-wide-product-operand-fits-and-matches-its-physical-issue
                            (arg 1) (issue-pin (car work-pins)))
                 (:instance stories260k-fit03-every-numbered-sampled-wide-product-operand-fits-and-matches-its-physical-issue
                            (arg 2) (issue-pin (car work-pins)))
                 s03-a-released-wide-slot-retires-the-original-sampled-transaction-after-numbered-intake)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
