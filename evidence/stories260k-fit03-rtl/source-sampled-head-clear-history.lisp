(in-package "SV")
(include-book "source-sampled-head-related-clear-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-live-observer-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-prefix-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-related-head-clear-boundary-p (prior pos ghost reference cursor)
  (and (s03-related-live-head-observer-state-p prior pos ghost reference cursor)
       (s03-clear-copy-latch-ready-p prior)
       (or (acl2::s03-reference-logit-clear-pin-state-p (acl2::stories260k-fixed-rom) pos reference)
           (acl2::s03-reference-head-mac-entry-p (acl2::stories260k-fixed-rom) pos reference))))

(local (defthmd s03-a-positive-budget-at-the-paired-clear-boundary-is-still-clearing
  (implies (and (s03-related-head-clear-boundary-p prior pos ghost reference cursor)
                (< 0 (acl2::s03-reference-logit-clear-clocks-left pos reference)))
    (acl2::s03-reference-logit-clear-pin-state-p (acl2::stories260k-fixed-rom) pos reference))
  :hints (("Goal"
           :in-theory (e/d (s03-related-head-clear-boundary-p
                            acl2::s03-reference-head-mac-entry-p acl2::s03-reference-logit-pin-state-p
                            acl2::s03-reference-logit-clear-clocks-left acl2::s03-reference-head-clear-block
                            acl2::s03-reference-head-logit-block acl2::tp-head acl2::tp-rms acl2::tp-block)
                           (acl2::tp-get acl2::s03-sampled-latched-transaction-matches-p
                            s03-related-live-head-observer-state-p s03-clear-copy-latch-ready-p))
           :do-not-induct t))))

(local (defthmd s03-the-combined-paired-budget-outlasts-a-clear-edge
  (implies (and (s03-related-live-head-observer-state-p prior pos ghost reference cursor)
                (acl2::s03-reference-logit-clear-pin-state-p (acl2::stories260k-fixed-rom) pos reference)
                (< 0 (acl2::s03-reference-logit-clear-clocks-left pos reference)))
    (< 1 (s03-head-clocks-left (s03-head-saved-cursor prior))))
  :hints (("Goal"
           :in-theory (e/d (s03-related-live-head-observer-state-p s03-synchronized-head-clocks-p
                            acl2::s03-reference-logit-clear-pin-state-p acl2::s03-reference-head-clocks-left)
                           (acl2::s03-reference-logit-clear-clocks-left acl2::tp-get
                            acl2::s03-sampled-latched-transaction-matches-p s03-head-command-state-p
                            s03-head-saved-cursor s03-head-clocks-left))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (cycle `(acl2::ts-cycle pin edge ,rom reference))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pin)))
       (post '(mv-nth 0 (s03-trained-work-edge prior pin)))
       (next `(mv-nth 0 ,obs))
       (ghost-next `(mv-nth 2 ,obs))
       (reference-next `(mv-nth 0 ,cycle))
       (cursor-next `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                       (s03-reference-transmit-word (s03-transmit-command ,pre)))))
    `(progn
       (local (defthmd s03-the-observed-clear-edge-saves-the-same-state-as-the-work-and-configured-edges
         (and (equal ,next ,post)
              (equal ,next (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration)))))
         :hints (("Goal"
                  :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common (s260-source-configuration))))
                  :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
                  :do-not-induct t))))
       (local (defthmd s03-a-related-released-clear-edge-matches-the-record-and-advances-the-boundary
         (implies (and (s03-related-head-clear-boundary-p prior pos ghost reference cursor)
                       (< 0 (acl2::s03-reference-logit-clear-clocks-left pos reference))
                       (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
                       (not (acl2::s03-sampled-reference-receives-clear-p reference)))
           (and (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,obs) ,reference-next
                                                   (mv-nth 1 ,cycle) (mv-nth 2 ,cycle))
                (s03-related-head-clear-boundary-p ,next pos ,ghost-next ,reference-next ,cursor-next)
                (equal (acl2::s03-reference-logit-clear-clocks-left pos ,reference-next)
                       (1- (acl2::s03-reference-logit-clear-clocks-left pos reference)))))
         :hints (("Goal"
                  :use (s03-a-positive-budget-at-the-paired-clear-boundary-is-still-clearing
                        s03-the-combined-paired-budget-outlasts-a-clear-edge
                        s03-the-observed-clear-edge-saves-the-same-state-as-the-work-and-configured-edges
                        (:instance stories260k-fit03-the-synchronized-clear-pin-matches-the-service-record-and-advances-the-ready-copy-latch
                                   (pins pin) (tx-cursor cursor))
                        (:instance stories260k-fit03-a-related-released-head-clock-preserves-the-paired-observer-state-until-arithmetic-finishes
                                   (tx-cursor cursor))
                        (:instance acl2::s03-a-released-logit-clear-pin-before-retirement-keeps-the-completed-clear-computation
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::pos pos) (acl2::s reference))
                        (:instance acl2::s03-a-released-retiring-logit-clear-pin-keeps-the-clear-computation-and-starts-the-macs-at-the-boundary
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::pos pos) (acl2::s reference)))
                  :in-theory (union-theories '(s03-related-head-clear-boundary-p
                                               s03-related-live-head-observer-state-p s03-trained-work-edge
                                               acl2::s03-reference-head-mac-entry-p acl2::tp-pins-p (:e equal) (:e binary-+) car-cons cdr-cons)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))))))

(local (defthm s03-the-reference-clear-budget-is-an-integer
  (integerp (acl2::s03-reference-logit-clear-clocks-left pos reference))
  :hints (("Goal" :in-theory (enable acl2::s03-reference-logit-clear-clocks-left)))
  :rule-classes :type-prescription))

(local (defun s03-paired-clear-prefix-induction (pins prior edge ghost reference cursor)
  (if (endp pins)
      (list prior edge ghost reference cursor)
    (b* ((pin (car pins))
         ((mv source & after-ghost) (s03-observe-sampled-source-edge prior pin edge ghost))
         ((mv after-reference & &) (acl2::ts-cycle pin edge (acl2::stories260k-fixed-rom) reference))
         ((mv & pre &) (s03-trained-work-edge prior pin))
         (after-cursor (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                         (s03-reference-transmit-word (s03-transmit-command pre)))))
      (s03-paired-clear-prefix-induction (cdr pins) source (1+ edge) after-ghost after-reference after-cursor)))))

(defthmd stories260k-fit03-every-released-related-logit-clear-prefix-matches-the-actual-records-and-advances-the-clear-budget
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list after & after-ghost after-reference)
        (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference))
       (after-cursor (cadddr (s03-run-active-sampler-command-history pins prior edge rom reference cursor)))
       (clear-before (acl2::s03-reference-logit-clear-clocks-left pos reference)))
    (implies (and (natp edge) (acl2::tp-pins-p pins)
                  (s03-related-head-clear-boundary-p prior pos ghost reference cursor)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom reference)
                  (<= (len pins) clear-before))
      (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference)
           (s03-related-head-clear-boundary-p after pos after-ghost after-reference after-cursor)
           (equal (acl2::s03-reference-logit-clear-clocks-left pos after-reference)
                  (- clear-before (len pins))))))
  :hints (("Goal"
           :induct (s03-paired-clear-prefix-induction pins prior edge ghost reference cursor)
           :in-theory (set-difference-theories
                        (union-theories '(s03-paired-clear-prefix-induction (:induction s03-paired-clear-prefix-induction)
                                          s03-source-and-reference-clocks-agree-p s03-source-and-reference-state-after-clocks
                                          s03-run-active-sampler-command-history
                                          acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                          s03-the-observed-clear-edge-saves-the-same-state-as-the-work-and-configured-edges
                                          acl2::tp-pins-p len natp nfix endp atom car-cons cdr-cons
                                          (:type-prescription len) s03-the-reference-clear-budget-is-an-integer
                                          acl2::fold-consts-in-+ acl2::associativity-of-+
                                          acl2::commutativity-of-+ (:e endp) (:e len) (:e zp)
                                          (:e <) (:e unary--) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :expand ((s03-source-and-reference-clocks-agree-p pins prior edge ghost (acl2::stories260k-fixed-rom) reference)
                    (s03-source-and-reference-state-after-clocks pins prior edge ghost (acl2::stories260k-fixed-rom) reference)
                    (s03-run-active-sampler-command-history pins prior edge (acl2::stories260k-fixed-rom) reference cursor))
           :use ((:instance s03-a-related-released-clear-edge-matches-the-record-and-advances-the-boundary (pin (car pins))))
           :do-not-induct t)))
