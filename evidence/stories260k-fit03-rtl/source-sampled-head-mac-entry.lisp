(in-package "SV")
(include-book "source-sampled-head-clear-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-to-related-sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-clear-ram-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-normalized-related-head-establishes-the-clear-boundary-and-its-clock-budget
  (implies (s03-related-sampled-head-entry-p prior edge ghost reference cursor pos ram)
    (and (s03-related-head-clear-boundary-p prior pos ghost reference cursor)
         (equal (acl2::s03-reference-logit-clear-clocks-left pos reference) 4096)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-sampled-head-entry-p s03-related-head-clear-boundary-p
                                        s03-related-live-head-observer-state-p s03-clear-copy-latch-ready-p
                                        s03-synchronized-head-clocks-p acl2::s03-reference-head-clock-state-p
                                        acl2::s03-reference-logit-clear-pin-state-p
                                        acl2::s03-reference-head-clocks-left acl2::s03-reference-logit-clear-clocks-left
                                        car-cons cdr-cons (:e equal) (:e consp) (:e acl2::nfix) (:e binary-+)
                                        (:e binary-*) (:e unary--) (:e <) (:e nth) (:e s03-head-live-cursor-p)
                                        (:e s03-head-clocks-left))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-clear-input-prefix-releases-every-physical-clock-from-the-normalized-head
  (implies (and (s03-related-sampled-head-entry-p prior edge ghost reference cursor pos ram)
                (acl2::tp-pins-p pins) (equal (len pins) 4096)
                (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                 pins edge (acl2::stories260k-fixed-rom) reference))
    (mv-nth 2 (s03-run-measured-head-score-clocks pins prior (s260-source-configuration))))
  :hints (("Goal"
           :use (s03-the-normalized-related-head-establishes-the-clear-boundary-and-its-clock-budget
                 (:instance acl2::s03-each-released-reference-pin-of-the-clear-prefix-has-an-active-head-plan-and-no-reply
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::pos pos) (acl2::s reference))
                 (:instance stories260k-fit03-every-related-live-head-prefix-releases-each-source-clock-and-preserves-the-command-state
                            (tx-cursor cursor)))
           :in-theory (union-theories '(s03-related-sampled-head-entry-p (:e equal) (:e <)
                                        (:e s03-head-live-cursor-p) (:e s03-head-clocks-left))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (tape '(acl2::tp-get :tape reference))
       (normalized `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram ,rom ,tape))
       (history `(s03-source-and-reference-state-after-clocks pins prior edge ghost ,rom reference))
       (after `(car ,history))
       (reference-after `(cadddr ,history))
       (cursor-after `(cadddr (s03-run-active-sampler-command-history pins prior edge ,rom reference cursor)))
       (n-after `(acl2::tp-read (list :n lane) (acl2::tp-get :ram ,reference-after) ,rom
                                (acl2::tp-get :tape ,reference-after)))
       (base `((s03-related-sampled-head-entry-p prior edge ghost reference cursor pos ram)
               (true-listp pins) (acl2::tp-pins-p pins) (equal (len pins) 4096)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge ,rom reference))))
    `(progn
       (defthmd stories260k-fit03-the-exact-released-clear-prefix-matches-every-service-record-and-enters-the-macs
         (implies (and ,@base)
           (and (acl2::ts-matches pins (s03-observed-sampled-source-trace pins prior edge ghost) edge ,rom reference)
                (s03-related-live-head-observer-state-p ,after pos (caddr ,history) ,reference-after ,cursor-after)
                (acl2::s03-reference-head-mac-entry-p ,rom pos ,reference-after)
                (equal (s03-head-saved-cursor ,after) '(1 99 0 0 0 0))))
         :hints (("Goal"
                  :use (s03-the-normalized-related-head-establishes-the-clear-boundary-and-its-clock-budget
                        stories260k-fit03-every-released-related-logit-clear-prefix-matches-the-actual-records-and-advances-the-clear-budget
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history pins) (rom ,rom))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (rom ,rom))
                        (:instance acl2::s03-the-exact-4096-released-clear-pins-run-the-clear-block-before-the-reference-macs
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::pos pos) (acl2::s reference))
                        (:instance stories260k-fit03-synchronized-head-budgets-identify-the-exact-physical-clear-and-mac-coordinates
                                   (cursor (s03-head-saved-cursor ,after)) (rom ,rom)
                                   (reference ,reference-after)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p s03-related-head-clear-boundary-p
                                               s03-related-live-head-observer-state-p acl2::s03-reference-head-mac-entry-p
                                               (:e <) (:e equal) (:e floor) (:e mod))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-the-exact-cleared-mac-entry-has-identical-zero-logits-and-signed-normalization
         (implies (and ,@base (unsigned-byte-p 9 probe) (unsigned-byte-p 6 lane))
           (and (equal (s03-physical-logit-row probe ,after) 0)
                (equal (acl2::tp-read (list :logit probe) (acl2::tp-get :ram ,reference-after)
                                      ,rom (acl2::tp-get :tape ,reference-after)) 0)
                (signed-byte-p 16 ,n-after)
                (equal (s03-physical-final-normalization-word lane ,after) (loghead 16 ,n-after))))
         :hints (("Goal"
                  :use (s03-the-clear-input-prefix-releases-every-physical-clock-from-the-normalized-head
                        (:instance stories260k-fit03-the-released-logit-clear-phase-zeroes-every-remaining-row-and-frames-the-final-normalization
                                   (common ,common) (row 0) (count 512))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (rom ,rom))
                        (:instance acl2::s03-the-exact-released-reference-clear-phase-zeroes-every-logit-and-preserves-normalization
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::s reference)
                                   (acl2::pos pos) (acl2::probe probe) (acl2::lane lane))
                        (:instance s03-physical-normalization-matches-reference-p-necc
                                   (normalized ,normalized) (tape ,tape))
                        (:instance acl2::s03-every-reference-final-normalization-lane-is-a-signed-sixteen-bit-activation
                                   (acl2::pos pos) (acl2::ram ram) (acl2::rom ,rom) (acl2::tape ,tape) (acl2::lane lane)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p unsigned-byte-p integer-range-p
                                               (:e expt)
                                               (:e posp) (:e <) (:e binary-*) (:e binary-+)
                                               (:e equal) (:e unsigned-byte-p))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
