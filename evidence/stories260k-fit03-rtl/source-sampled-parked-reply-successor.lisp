(in-package "SV")
(include-book "source-sampled-parked-reply-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-saved-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-generator-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-write-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-reply-clock-write-enable-is-the-measured-tape-cea
  (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre))
         (s260-pin '("tape_ram" . "CEA") pre))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-tape-primitive-inputs s03-measured-paths s260-pin
                            pairlis$ svex-env-lookup-of-cons-split)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-a-reply-keeps-each-token-within-the-physical-tape-address-width
  (implies (and (natp probe) (< probe (len tape)) (<= (len tape) 129))
    (unsigned-byte-p 11 probe))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p) :do-not-induct t))))

(local (defthmd s03-the-two-physical-packet-tape-counter-strobes-are-clear-and-append
  (let ((commands (s03-measured-paths *s03-packet-output-paths* pre)))
    (and (equal (nth 1 commands) (s260-pin "clear" pre))
         (equal (nth 2 commands) (s260-pin "append_ok" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-parked-core-post-busy-observation-reads-the-next-saved-contact
  (b* (((mv next & post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv & after &) (s03-work-edge (s03-source-edge-environment next pins common))))
    (equal (s260-pin "core_busy" post) (s260-pin "core_busy" after)))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '("core_busy")))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '("core_busy"))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                        (:e s03-contact-saved-state-check-p) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,work))
       (work-next `(mv-nth 0 ,work))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pins ,common)))
       (next `(mv-nth 0 (s03-configured-source-edge prior pins ,common)))
       (observer '(s03-observe-sampled-source-edge prior pins edge ghost))
       (ref '(acl2::ts-cycle pins edge rom reference))
       (ref-next `(mv-nth 0 ,ref))
       (tx '(acl2::tp-get :tx reference))
       (tape '(acl2::tp-get :tape reference))
       (cache '(nfix (acl2::tp-get :cached reference)))
       (probe `(s03-saved-tape-matches-logical-tape-p-witness ,tape ,next))
       (after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                 (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (base `((equal (car pins) 1) (bitp (cadr pins)) ,tx
               (s03-sampled-parked-command-state-p prior ghost reference cursor)))
       (sizes `((<= (len ,tape) 129) (unsigned-byte-p 8 ,cache)))
       (partial '((not (acl2::tp-get :partial reference)) (equal (acl2::tp-get :wait reference) 0))))
    `(progn
       (local (defthmd s03-the-related-reply-clock-keeps-the-entire-physical-tape-prefix
         (implies (and ,@base (<= (len ,tape) 129))
           (s03-saved-tape-matches-logical-tape-p ,tape ,next))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-parked-reply-clock-observes-idle-engines-and-disables-all-command-and-write-strobes
                        (:instance s03-the-reply-clock-write-enable-is-the-measured-tape-cea (pre ,pre))
                        (:instance s03-a-reply-keeps-each-token-within-the-physical-tape-address-width (tape ,tape) (probe ,probe))
                        (:instance s03-saved-tape-matches-logical-tape-p-necc (tape ,tape) (saved prior) (probe ,probe))
                        (:instance stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls
                                   (probe ,probe)))
                  :expand ((s03-saved-tape-matches-logical-tape-p ,tape ,next))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p s03-service-command-state-matches-reference-p
                                               s03-trained-work-edge (:e bitp))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-reply-clock-frames-both-counters-and-the-empty-physical-parser
         (implies (and ,@base ,@sizes ,@partial)
           (and (equal (nth 6 (s03-saved-parser-and-counters ,next)) (len ,tape))
                (equal (nth 7 (s03-saved-parser-and-counters ,next)) ,cache)
                (s03-saved-parser-fields-defined-p ,next) (s03-saved-parser-matches-reference-p ,next nil 0)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-parked-reply-clock-has-defined-parser-inputs-and-matched-tape-counter-contacts
                        (:instance s03-the-two-physical-packet-tape-counter-strobes-are-clear-and-append (pre ,configured))
                        (:instance s03-the-next-saved-tape-counts-follow-the-physical-reset-clear-done-and-append-contacts
                                   (common ,common))
                        (:instance s03-a-physical-reply-or-in-progress-send-keeps-the-next-saved-parser-defined-and-empty
                                   (common ,common)))
                  :in-theory (union-theories '(s03-reference-tape-counter-clock cons-equal car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-reply-clock-keeps-the-observer-parked-and-read-free
         (implies (and ,@base)
           (and (equal (mv-nth 2 ,observer) '(nil nil))
                (s03-physical-core-engines-are-parked-p ,work-next)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-parked-reply-clock-observes-idle-engines-and-disables-all-command-and-write-strobes
                        (:instance stories260k-fit03-a-released-clock-without-a-start-keeps-the-three-actual-core-engines-parked
                                   (common ,common))
                        (:instance s03-a-parked-core-post-busy-observation-reads-the-next-saved-contact
                                   (common ,common))
                        (:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                                   (prior ,work-next) (common ,common))
                        (:instance s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero
                                   (env (s03-source-edge-environment ,work-next pins ,common)))
                        (:instance s03-the-parked-core-with-idle-iterative-engines-emits-no-core-work
                                   (env ,env) (owner (car ghost)) (earlier-reads (cadr ghost))))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p s03-observe-sampled-source-edge
                                               s03-sampled-observer-next-ownership mv-nth binary-append car-cons cdr-cons
                                               (:e endp) (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-released-reply-clock-matches-the-record-and-preserves-the-parked-command-state
         (implies (and ,@base ,@sizes ,@partial)
           (and (s03-sampled-clock-record-agrees-p rom (mv-nth 1 ,observer) ,ref-next (mv-nth 1 ,ref) (mv-nth 2 ,ref))
                (s03-sampled-parked-command-state-p (mv-nth 0 ,observer) (mv-nth 2 ,observer) ,ref-next ,after)
                (not (acl2::tp-get :partial ,ref-next)) (equal (acl2::tp-get :wait ,ref-next) 0)
                (equal (acl2::tp-get :tape ,ref-next) ,tape)
                (equal (acl2::tp-get :cached ,ref-next) (acl2::tp-get :cached reference))))
         :hints (("Goal"
                  :use (stories260k-fit03-the-parked-reply-clock-matches-the-reference-and-preserves-the-idle-sampler-and-receiver-relation
                        stories260k-fit03-the-related-parked-reply-clock-observes-idle-engines-and-disables-all-command-and-write-strobes
                        s03-the-related-reply-clock-keeps-the-observer-parked-and-read-free
                        s03-the-related-reply-clock-frames-both-counters-and-the-empty-physical-parser
                        s03-the-related-reply-clock-keeps-the-entire-physical-tape-prefix
                        (:instance s03-on-a-released-idle-source-clock-the-physical-generator-saved-words-do-not-change
                                   (common ,common))
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (common ,common))
                        ,@(loop$ for field in '(:plan :phase :partial :wait :tape :cached :seed :rng) collect
                           `(:instance s03-a-transmitting-reference-clock-advances-only-the-uarts-and-emits-no-work
                                       (field ,field))))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p s03-service-command-state-matches-reference-p
                                               s03-trained-work-edge car-cons cdr-cons (:e member-equal) (:e equal) (:e nfix))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
