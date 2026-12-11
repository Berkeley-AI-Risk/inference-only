(in-package "SV")
(include-book "source-sampled-clear-parser-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-core-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-preterminal-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-clear-header-tape-length-through-capacity-fits-the-eight-bit-counter
  (implies (<= (len tape) 128) (unsigned-byte-p 8 (len tape)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (core '(car (s03-pre-head-saved-cursor prior)))
       (phase '(car (s03-service-sampler-state prior)))
       (sample `(if (equal ,phase 0) 0 1))
       (partial '(acl2::tp-get :partial reference))
       (tape '(acl2::tp-get :tape reference))
       (wait '(nth 5 (s03-saved-parser-and-counters prior)))
       (base `((equal (car pin) 1) (s03-service-command-state-matches-reference-p prior reference)
               (s03-saved-parser-fields-defined-p prior) (s03-saved-transmit-state-matches-reference-p prior cursor nil)
               (acl2::s03-reference-settings-deadline-p reference) (<= (len ,tape) 128)
               (bitp ,core) (unsigned-byte-p 4 ,phase)
               (acl2::s03-sampled-reference-receives-clear-p reference))))
    `(progn
       (local (defthmd s03-clear-suppresses-the-real-done-contact-in-both-snapshots-even-at-the-terminal-row
         (implies (and ,@base)
           (and (equal (s260-pin "clear" ,pre) 1)
                (equal (s260-pin "done" ,pre) 0)
                (equal (s260-pin "done" ,configured) 0)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-uart-history-determines-physical-clear-without-a-completion-or-winner-premise
                        (:instance s03-an-accepted-physical-clear-emits-no-observed-core-or-tape-work
                                   (env ,env) (owner nil) (earlier-reads nil))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (env ,env) (paths '("done"))))
                  :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths s260-pin
                                               car-cons cdr-cons (:e s03-known-measured-paths-p)
                                               (:e endp) (:e svar) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-clear-clock-derives-the-physical-header-with-completion-suppressed
         (implies (and ,@base)
           (and (equal (s260-pin "done" ,pre) 0)
                (s03-physical-packet-header-state-p ,configured ,partial ,wait (len ,tape) ,core ,sample 0 0)
                (implies (equal (cadr ,partial) 3) (equal ,wait (acl2::tp-get :wait reference)))))
         :hints (("Goal"
                  :use (s03-clear-suppresses-the-real-done-contact-in-both-snapshots-even-at-the-terminal-row
                        (:instance s03-a-clear-header-tape-length-through-capacity-fits-the-eight-bit-counter
                                   (tape ,tape))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input (pins pin) (common ,common))
                        (:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                                   (pins pin) (common ,common) (tx nil))
                        (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                                   (pins pin) (common ,common))
                        (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts (env ,env))
                        (:instance stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (env ,env) (paths '("rst_n" "core_busy" "sample_busy")))
                        (:instance s03-the-physical-command-header-follows-from-related-defined-parser-fields-and-measured-controls
                                   (pins pin) (common ,common) (core-busy ,core) (sample-busy ,sample) (done 0) (winner 0)))
                  :in-theory (union-theories '(s03-configured-source-edge acl2::s03-reference-settings-deadline-p
                                               s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                               (:e s03-known-measured-paths-p) (:e endp) (:e svar)
                                               (:e bitp) (:e unsigned-byte-p) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
