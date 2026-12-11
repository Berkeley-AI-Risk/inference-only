(in-package "SV")
(include-book "source-sampled-parked-command-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-transmitting-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-input-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reply-parser"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-related-length"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-empty-related-reference-prefix-has-zero-physical-parser-index
  (implies (s03-saved-parser-matches-reference-p saved nil wait)
    (equal (nth 0 (s03-saved-parser-and-counters saved)) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-saved-parser-matches-reference-p
                                        s03-parser-prefix-matches-registers-p
                                        (:e len) (:e car) (:e cdr) (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-bounded-tape-length-fits-the-reply-parser-counter
  (implies (<= (len tape) 129)
    (and (unsigned-byte-p 8 (len tape)) (< (len tape) 255)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p) :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pins ,common)))
       (tx '(acl2::tp-get :tx reference))
       (tape '(acl2::tp-get :tape reference))
       (cache '(nfix (acl2::tp-get :cached reference)))
       (named '("rst_n" "sending" "core_busy" "sample_busy" "done" "clear" "append_ok"))
       (base `((equal (car pins) 1) ,tx (s03-sampled-parked-command-state-p prior ghost reference cursor)))
       (transfer `((not (acl2::tp-get :partial reference)) (<= (len ,tape) 129) (unsigned-byte-p 8 ,cache)))
       (ports `((equal (s260-pin "rst_n" ,pre) 1) (equal (s260-pin "sending" ,pre) 1)
                (equal (s260-pin "core_busy" ,pre) 0) (equal (s260-pin "sample_busy" ,pre) 0)
                (equal (s260-pin "done" ,pre) 0) (equal (s260-pin "clear" ,pre) 0)
                (equal (s260-pin "append_ok" ,pre) 0) (equal (s260-pin "start" ,pre) 0)
                (equal (s260-pin "seed_write" ,pre) 0) (equal (s260-pin "respond" ,pre) 0)
                (equal (s260-pin "score_write" ,pre) 0) (equal (s260-pin '("sampler" . "phase") ,pre) 0)
                (equal (s260-pin '("tape_ram" . "CEA") ,pre) 0)
                (s260-binding-agrees-p *s03-parked-issue-busy-bindings* ,env))))
    `(progn
       (defthmd stories260k-fit03-the-related-parked-reply-clock-observes-idle-engines-and-disables-all-command-and-write-strobes
         (implies (and ,@base) (and ,@ports))
         :hints (("Goal"
                  :use ((:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                                   (common ,common) (tx ,tx))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths '("sending")) (env ,env))
                        (:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                                   (common ,common))
                        (:instance s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero
                                   (env ,env))
                        (:instance stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase (common ,common))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input (common ,common))
                        (:instance s03-the-physical-transmitter-and-idle-sampler-disable-completion-and-all-command-strobes
                                   (env ,env))
                        (:instance s03-a-parked-clock-without-an-append-or-completion-has-no-score-or-tape-write
                                   (env ,env)))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p s03-configured-source-edge
                                               s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                               (:e s03-known-measured-paths-p) (:e unsigned-byte-p)
                                               (:e svar) (:e endp) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-the-related-parked-reply-clock-has-defined-parser-inputs-and-matched-tape-counter-contacts
         (implies (and ,@base ,@transfer)
           (and (s03-parser-inputs-defined-at-clock-p ,configured)
                (equal (s260-pin "rst_n" ,configured) 1) (equal (s260-pin "sending" ,configured) 1)
                (equal (s260-pin "done" ,configured) 0) (equal (s260-pin "clear" ,configured) 0)
                (equal (s260-pin "append_ok" ,configured) 0)
                (equal (s260-pin "length" ,configured) (len ,tape))
                (equal (s260-pin "cached" ,configured) ,cache)
                (< (s260-pin "length" ,configured) 255)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-parked-reply-clock-observes-idle-engines-and-disables-all-command-and-write-strobes
                        stories260k-fit03-the-actual-tape-and-cache-length-contacts-read-the-related-reference-counts
                        (:instance s03-a-bounded-tape-length-fits-the-reply-parser-counter (tape ,tape))
                        (:instance s03-an-empty-related-reference-prefix-has-zero-physical-parser-index
                                   (saved prior) (wait (nfix (acl2::tp-get :wait reference))))
                        (:instance s03-a-released-parser-clock-has-defined-inputs-from-related-saved-packet-and-serializer-state
                                   (common ,common) (tx ,tx))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths ',(append named '("length" "cached"))) (env ,env)))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p s03-service-command-state-matches-reference-p
                                               s03-configured-source-edge s03-trained-work-edge s03-measured-paths
                                               s260-pin cons-equal car-cons cdr-cons (:e s03-known-measured-paths-p)
                                               (:e svar) (:e endp) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
