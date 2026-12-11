(in-package "SV")
(include-book "source-sampled-reusable-append-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-dispatch-physical-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-command-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reusable-reply-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((common '(s260-source-configuration))
       (clock '(s03-observe-sampled-source-edge prior pins edge ghost))
       (cycle '(acl2::ts-cycle pins edge rom reference))
       (source `(mv-nth 0 ,clock)) (after `(mv-nth 0 ,cycle)) (owner `(mv-nth 2 ,clock))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pins)))
       (next-cursor `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                      (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (tape '(acl2::tp-get :tape reference))
       (base `((equal (car pins) 1) (bitp (cadr pins)) (not (acl2::tp-get :tx reference))
               (s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
               (acl2::s03-sampled-reference-append-token reference) (< (len ,tape) 128))))
    `(progn
       (local (defthmd s03-a-related-legal-append-decodes-only-the-actual-append-strobe
         (implies (and ,@base)
           (and (equal (s260-pin "clear" ,pre) 0) (equal (s260-pin "start" ,pre) 0)
                (equal (s260-pin "seed_write" ,pre) 0) (equal (s260-pin "append_ok" ,pre) 1)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                        (:instance s03-a-released-reference-append-drives-the-physical-tape-token-and-success-reply
                                   (sampled reference) (common ,common) (length (len ,tape)) (winner 0)
                                   (physical-wait (nth 5 (s03-saved-parser-and-counters prior)))))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-service-command-state-matches-reference-p s03-trained-work-edge
                                               s03-measured-paths s260-pin cons-equal car-cons cdr-cons (:e endp) (:e svar))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-actual-legal-append-matches-and-starts-a-reusable-reply
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p (list pins) prior edge ghost rom reference)
                (s03-reusable-sampled-reply-p ,source ,owner ,after ,next-cursor rom)))
         :hints (("Goal"
                  :use (s03-a-related-legal-append-decodes-only-the-actual-append-strobe
                        stories260k-fit03-the-actual-legal-append-from-a-reusable-state-matches-and-keeps-the-command-fields-related
                        s03-a-released-idle-dispatch-without-clear-or-start-keeps-the-core-parked-and-unowned
                        s03-a-released-idle-dispatch-without-clear-or-seed-write-preserves-the-idle-sampler-and-generator
                        s03-a-legal-reference-append-retains-the-cached-prefix-and-grows-a-valid-uncached-suffix
                        s03-a-legal-reference-append-reply-has-the-current-receiver-and-an-explicit-empty-parser
                        (:instance s03-an-idle-dispatch-with-a-preserved-reference-cache-keeps-the-actual-cache-correct (after ,after))
                        (:instance s03-a-cleared-reference-parser-and-every-source-pending-word-satisfy-the-payload-invariant
                                   (saved ,source) (reference ,after))
                        (:instance acl2::s03-a-legal-reference-append-changes-the-tape-and-reply-without-changing-the-cache-or-generator
                                   (acl2::sampled reference) (acl2::edge edge) (acl2::pins pins) (acl2::rom rom)))
                  :in-theory (union-theories '(s03-reusable-sampled-reply-p s03-reusable-sampled-parked-state-p
                                               s03-sampled-parked-command-state-p s03-sampled-ready-cache-state-p
                                               s03-trained-work-edge acl2::s03-reference-settings-deadline-p
                                               car-cons cdr-cons (:e bitp) (:e nfix) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
