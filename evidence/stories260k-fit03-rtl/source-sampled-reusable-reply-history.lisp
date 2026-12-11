(in-package "SV")
(include-book "source-sampled-reusable-reply-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reply-pin-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-observed-reply-state-is-the-configured-source-successor
  (equal (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))
         (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-reusable-reply-history-induction (pins prior edge ghost rom reference cursor)
  (if (endp pins) (list prior edge ghost reference cursor)
    (b* ((pin (car pins))
         ((mv next & owner) (s03-observe-sampled-source-edge prior pin edge ghost))
         ((mv next-ref & &) (acl2::ts-cycle pin edge rom reference))
         ((mv & pre &) (s03-trained-work-edge prior pin))
         (next-tx (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                    (s03-reference-transmit-word (s03-transmit-command pre)))))
      (s03-reusable-reply-history-induction (cdr pins) next (1+ edge) owner rom next-ref next-tx)))))

(defthmd stories260k-fit03-every-released-reply-prefix-matches-and-preserves-the-reusable-service-state
  (b* (((list source & owner after)
        (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference))
       (tx (cadddr (s03-run-active-sampler-command-history pins prior edge rom reference cursor))))
    (implies (and (natp edge) (acl2::tp-pins-p pins)
                  (s03-reusable-sampled-reply-p prior ghost reference cursor rom)
                  (s03-reference-released-reply-prefix-p pins edge rom reference))
      (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference)
           (s03-reusable-sampled-reply-p source owner after tx rom))))
  :hints (("Goal"
           :induct (s03-reusable-reply-history-induction pins prior edge ghost rom reference cursor)
           :in-theory (union-theories '(s03-reusable-reply-history-induction (:induction s03-reusable-reply-history-induction)
                                        s03-source-and-reference-clocks-agree-p s03-source-and-reference-state-after-clocks
                                        s03-run-active-sampler-command-history s03-reference-released-reply-prefix-p
                                        s03-the-observed-reply-state-is-the-configured-source-successor
                                        acl2::tp-pins-p natp nfix endp atom car-cons cdr-cons
                                        (:e endp) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference)
                    (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference)
                    (s03-run-active-sampler-command-history pins prior edge rom reference cursor))
           :use ((:instance stories260k-fit03-a-binary-released-reply-clock-matches-and-keeps-the-next-command-state-reusable
                            (pins (car pins))))
           :do-not-induct t)))

(defthmd stories260k-fit03-every-binary-reply-history-matches-up-to-exhaustion-reset-or-the-next-command
  (b* (((mv prefix suffix) (s03-split-released-reply-pins pins edge rom reference))
       ((list source at owner after)
        (s03-source-and-reference-state-after-clocks prefix prior edge ghost rom reference))
       (tx (cadddr (s03-run-active-sampler-command-history prefix prior edge rom reference cursor))))
    (implies (and (natp edge) (acl2::tp-pins-p pins) (s03-reusable-sampled-reply-p prior ghost reference cursor rom))
      (and (equal (append prefix suffix) pins)
           (acl2::tp-pins-p suffix)
           (s03-source-and-reference-clocks-agree-p prefix prior edge ghost rom reference)
           (s03-reusable-sampled-parked-state-p source owner after tx rom)
           (implies (and (consp suffix) (acl2::tp-get :tx after))
             (equal (caar suffix) 0))
           (equal at (+ edge (len prefix))))))
  :hints (("Goal"
           :use (s03-the-binary-reply-split-ends-at-exhaustion-reset-or-the-next-command
                 (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                            (pins (mv-nth 0 (s03-split-released-reply-pins pins edge rom reference))))
                 (:instance stories260k-fit03-every-released-reply-prefix-matches-and-preserves-the-reusable-service-state
                            (pins (mv-nth 0 (s03-split-released-reply-pins pins edge rom reference)))))
           :in-theory (union-theories '(s03-reusable-sampled-reply-p) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
