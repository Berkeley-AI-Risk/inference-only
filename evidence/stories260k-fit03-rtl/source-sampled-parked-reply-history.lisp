(in-package "SV")
(include-book "source-sampled-parked-reply-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-reply-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-state-projections"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-reference-released-reply-prefix-p (pins edge rom reference)
  (if (endp pins)
      t
    (b* (((mv after & &) (acl2::ts-cycle (car pins) edge rom reference)))
      (and (equal (caar pins) 1) (acl2::tp-get :tx reference)
           (s03-reference-released-reply-prefix-p (cdr pins) (1+ edge) rom after)))))

(defund s03-related-parked-reply-state-p (source ghost reference cursor rom)
  (and (s03-sampled-parked-command-state-p source ghost reference cursor)
       (s03-sampled-ready-cache-state-p source reference rom)
       (not (acl2::tp-get :partial reference))
       (equal (acl2::tp-get :wait reference) 0)
       (<= (len (acl2::tp-get :tape reference)) 129)
       (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference)))))

(local (defthmd s03-a-related-released-reply-edge-preserves-the-command-and-cache-relation
  (b* (((mv after record next-ghost) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv reference-next effects commit) (acl2::ts-cycle pin edge rom reference))
       ((mv & pre &) (s03-trained-work-edge prior pin))
       (after-cursor (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                       (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pin) 1) (bitp (cadr pin)) (acl2::tp-get :tx reference)
                  (s03-related-parked-reply-state-p prior ghost reference cursor rom))
      (and (s03-sampled-clock-record-agrees-p rom record reference-next effects commit)
           (s03-related-parked-reply-state-p after next-ghost reference-next after-cursor rom))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-related-released-reply-clock-matches-the-record-and-preserves-the-parked-command-state
                            (pins pin))
                 (:instance stories260k-fit03-a-released-related-reply-clock-preserves-the-ready-cache-for-the-next-request
                            (pins pin)))
           :in-theory (union-theories '(s03-related-parked-reply-state-p s03-trained-work-edge (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defun s03-parked-reply-prefix-induction (pins prior edge ghost rom reference cursor)
  (if (endp pins)
      (list prior edge ghost reference cursor)
    (b* ((pin (car pins))
         ((mv source & after-ghost) (s03-observe-sampled-source-edge prior pin edge ghost))
         ((mv after-reference & &) (acl2::ts-cycle pin edge rom reference))
         ((mv & pre &) (s03-trained-work-edge prior pin))
         (after-cursor (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                         (s03-reference-transmit-word (s03-transmit-command pre)))))
      (s03-parked-reply-prefix-induction (cdr pins) source (1+ edge) after-ghost rom after-reference after-cursor)))))

(local (defthmd s03-an-observed-reply-pin-and-the-command-clock-save-the-same-source
  (equal (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))
         (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-every-released-related-reply-prefix-matches-the-actual-records-and-preserves-the-parked-state
  (b* (((list source & after-ghost after-reference)
        (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference))
       (after-cursor (cadddr (s03-run-active-sampler-command-history pins prior edge rom reference cursor))))
    (implies (and (natp edge) (acl2::tp-pins-p pins)
                  (s03-related-parked-reply-state-p prior ghost reference cursor rom)
                  (s03-reference-released-reply-prefix-p pins edge rom reference))
      (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference)
           (s03-related-parked-reply-state-p source after-ghost after-reference after-cursor rom))))
  :hints (("Goal"
           :induct (s03-parked-reply-prefix-induction pins prior edge ghost rom reference cursor)
           :in-theory (set-difference-theories
                        (union-theories '(s03-parked-reply-prefix-induction (:induction s03-parked-reply-prefix-induction)
                                          s03-source-and-reference-clocks-agree-p s03-source-and-reference-state-after-clocks
                                          s03-run-active-sampler-command-history s03-reference-released-reply-prefix-p
                                          s03-an-observed-reply-pin-and-the-command-clock-save-the-same-source
                                          acl2::tp-pins-p len natp nfix endp atom car-cons cdr-cons
                                          (:e endp) (:e len) (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :expand ((s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference)
                    (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference)
                    (s03-run-active-sampler-command-history pins prior edge rom reference cursor))
           :use ((:instance s03-a-related-released-reply-edge-preserves-the-command-and-cache-relation (pin (car pins))))
           :do-not-induct t)))
