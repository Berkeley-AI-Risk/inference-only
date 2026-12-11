(in-package "SV")
(include-book "source-sampled-pre-head-wide-issue-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-wide-entry-cursor-gives-the-static-decoder-coordinate-widths
  (implies (s14-progress-domain (list 1 0 pc 0 i j k ell pos limit))
    (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 pos)))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 i j k ell pos limit))))
           :in-theory (union-theories '(nth len true-listp car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-wide-slot-retires-the-original-sampled-transaction-after-numbered-intake
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited (car work-pins) common)))
       (held (s03-service-state-after-pins work-pins waited common))
       ((mv & retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (args (cadr tx))
       (measured (s03-measured-paths (s260-operand-outputs) issue)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-equal code '(5 6 7)) (not (s03-pre-head-projection-site-p pc))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (consp work-pins) (true-listp work-pins) (equal (len work-pins) 5)
                  (s03-released-uncancelled-core-pin-prefix-p work-pins waited common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0)
                  (s03-wide-numbered-issue-matches-p 0 (car tx) args measured)
                  (s03-wide-numbered-issue-matches-p 1 (car tx) args measured)
                  (s03-wide-numbered-issue-matches-p 2 (car tx) args measured))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) (loghead 64 (cadddr tx))))))
  :hints (("Goal"
           :use (s03-a-wide-entry-cursor-gives-the-static-decoder-coordinate-widths
                 s03-the-pre-head-controller-enables-the-narrow-engine-exactly-at-the-seven-projection-sites
                 (:instance s03-the-two-released-intake-clocks-leave-the-original-transaction-ready-to-issue
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins work-pins) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge
                                                 (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))))
                 (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                            (age 0) (pin fetch-pin) (common (s260-source-configuration))
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-numbered-wide-issue-checks-establish-the-pipeline-operand-hypotheses
                            (code (car (s14-progress-decode pc pos)))
                            (args (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (issue (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                        (mv-nth 0 (s03-work-edge
                                                   (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                        wait-pin (s260-source-configuration))))
                                      (car work-pins) (s260-source-configuration))))))
                 (:instance stories260k-fit03-a-released-wide-product-slot-with-matching-operands-retires-the-active-sampled-reference-value
                            (issue-and-work work-pins) (common (s260-source-configuration))
                            (rom (acl2::stories260k-fixed-rom))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge
                                                 (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration)))))
                            (sampled (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom)
                                        (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))))
                            (greedy (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom)
                                        (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy)))))
                            (shadow (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom)
                                           (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy))
                                           (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty))
                                           (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty)))))
                            (dirty (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom)
                                           (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy))
                                           (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty))
                                           (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty)))))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
