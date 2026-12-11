(in-package "SV")
(include-book "source-sampled-parked-reply-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-owner-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-parked-tape-through-one-committed-token-fits-the-eight-bit-length-word
  (implies (<= (len tape) 129) (unsigned-byte-p 8 (len tape)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (config `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (tape '(acl2::tp-get :tape reference))
       (partial '(acl2::tp-get :partial reference))
       (wait '(nth 5 (s03-saved-parser-and-counters prior)))
       (bindings `(s260-binding-agrees-p *s03-parked-issue-busy-bindings* ,env))
       (base '((s03-sampled-parked-command-state-p prior ghost reference cursor)
               (equal (car pin) 1) (not (acl2::tp-get :tx reference))
               (acl2::s03-reference-settings-deadline-p reference)
               (<= (len (acl2::tp-get :tape reference)) 129))))
    `(progn
       (local (defthmd s03-a-released-parked-nontransmitting-clock-has-all-five-idle-parser-ports
         (implies (and ,@base)
           (and ,bindings
                (equal (s260-pin "rst_n" ,config) 1)
                (equal (s260-pin "sending" ,config) 0)
                (equal (s260-pin "core_busy" ,config) 0)
                (equal (s260-pin "sample_busy" ,config) 0)
                (equal (s260-pin "done" ,config) 0)))
         :hints (("Goal"
                  :use ((:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                                   (pins pin) (common ,common))
                        (:instance s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero (env ,env))
                        (:instance s03-the-source-sampler-with-saved-phase-zero-has-no-completion-strobe
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase (pins pin) (common ,common))
                        (:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode (pins pin) (common ,common) (tx nil))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input (pins pin) (common ,common))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths '("rst_n" "core_busy" "sample_busy" "done")) (env ,env)))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p s03-configured-source-edge s03-measured-paths s260-pin
                                               car-cons cdr-cons cons-equal (:e s03-known-measured-paths-p)
                                               (:e unsigned-byte-p) (:e bitp) (:e endp) (:e svar) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-parked-command-clock-derives-the-actual-idle-parser-header
         (implies (and ,@base)
           (and ,bindings
                (s03-physical-packet-header-state-p ,config ,partial ,wait (len ,tape) 0 0 0 0)
                (implies (equal (cadr ,partial) 3) (equal ,wait (acl2::tp-get :wait reference)))))
         :hints (("Goal"
                  :use (s03-a-released-parked-nontransmitting-clock-has-all-five-idle-parser-ports
                        (:instance s03-a-parked-tape-through-one-committed-token-fits-the-eight-bit-length-word (tape ,tape))
                        (:instance s03-the-physical-command-header-follows-from-related-defined-parser-fields-and-measured-controls
                                   (pins pin) (common ,common) (core-busy 0) (sample-busy 0) (done 0) (winner 0)))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p acl2::s03-reference-settings-deadline-p
                                               (:e bitp) (:e unsigned-byte-p) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
