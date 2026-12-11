(in-package "SV")
(include-book "source-sampled-head-mac-clock-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-related-mac-history-starts-with-a-positive-integer-clock-budget
  (let ((left (s03-head-clocks-left (s03-head-saved-cursor prior))))
    (implies (s03-related-mac-clock-state-p prior pos ghost reference cursor)
      (and (integerp left) (<= 1 left))))
  :hints (("Goal"
           :in-theory (e/d (s03-related-mac-clock-state-p s03-related-live-head-observer-state-p
                            s03-synchronized-head-clocks-p acl2::s03-reference-head-clocks-left
                            acl2::s03-reference-logit-clocks-left acl2::s03-reference-logit-pin-state-p
                            acl2::s03-reference-head-clear-block acl2::s03-reference-head-logit-block
                            acl2::tp-head acl2::tp-rms acl2::tp-block
                            unsigned-byte-p integer-range-p nfix natp)
                           (acl2::tp-get s03-head-saved-cursor s03-head-clocks-left))
           :do-not-induct t))))

(local (defthmd s03-the-observed-mac-history-and-command-history-use-the-same-source-successor
  (equal (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))
         (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-a-pin-tail-has-zero-length-exactly-when-it-has-no-remaining-pin
  (equal (equal (len pins) 0) (not (consp pins)))
  :hints (("Goal" :in-theory (enable len)))))

(local (defun s03-paired-mac-history-induction (pins prior edge ghost reference cursor)
  (if (endp pins)
      (list prior edge ghost reference cursor)
    (b* ((pin (car pins))
         ((mv source & after-ghost) (s03-observe-sampled-source-edge prior pin edge ghost))
         ((mv after-reference & &) (acl2::ts-cycle pin edge (acl2::stories260k-fixed-rom) reference))
         ((mv & pre &) (s03-trained-work-edge prior pin))
         (after-cursor (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                         (s03-reference-transmit-word (s03-transmit-command pre)))))
      (s03-paired-mac-history-induction (cdr pins) source (1+ edge) after-ghost after-reference after-cursor)))))

(defthmd stories260k-fit03-every-released-related-mac-prefix-matches-the-actual-service-records-up-to-and-including-retirement
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list after & after-ghost after-reference)
        (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference))
       (after-cursor (cadddr (s03-run-active-sampler-command-history pins prior edge rom reference cursor)))
       (left (s03-head-clocks-left (s03-head-saved-cursor prior))))
    (implies (and (natp edge) (acl2::tp-pins-p pins)
                  (s03-related-mac-clock-state-p prior pos ghost reference cursor)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom reference)
                  (<= (len pins) left))
      (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference)
           (equal (s03-head-clocks-left (s03-head-saved-cursor after)) (- left (len pins)))
           (implies (< (len pins) left)
             (s03-related-mac-clock-state-p after pos after-ghost after-reference after-cursor)))))
  :hints (("Goal"
           :induct (s03-paired-mac-history-induction pins prior edge ghost reference cursor)
           :in-theory (set-difference-theories
                        (union-theories '(s03-paired-mac-history-induction (:induction s03-paired-mac-history-induction)
                                          s03-source-and-reference-clocks-agree-p s03-source-and-reference-state-after-clocks
                                          s03-run-active-sampler-command-history
                                          acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                          s03-the-observed-mac-history-and-command-history-use-the-same-source-successor
                                          s03-trained-work-edge acl2::tp-pins-p len natp nfix endp atom car-cons cdr-cons
                                          s03-a-pin-tail-has-zero-length-exactly-when-it-has-no-remaining-pin
                                          (:type-prescription len) acl2::fold-consts-in-+
                                          acl2::associativity-of-+ acl2::commutativity-of-+
                                          (:e endp) (:e len) (:e zp) (:e <) (:e unary--) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :expand ((s03-source-and-reference-clocks-agree-p pins prior edge ghost (acl2::stories260k-fixed-rom) reference)
                    (s03-source-and-reference-state-after-clocks pins prior edge ghost (acl2::stories260k-fixed-rom) reference)
                    (s03-run-active-sampler-command-history pins prior edge (acl2::stories260k-fixed-rom) reference cursor))
           :use (s03-the-related-mac-history-starts-with-a-positive-integer-clock-budget
                 (:instance stories260k-fit03-an-actual-released-related-mac-clock-matches-every-event-and-advances-the-proof-state
                            (pin (car pins)) (tx-cursor cursor)))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use s03-the-related-mac-history-starts-with-a-positive-integer-clock-budget
           :do-not-induct t)))
