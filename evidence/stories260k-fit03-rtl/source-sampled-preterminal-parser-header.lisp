(in-package "SV")
(include-book "source-sampled-nonterminal-parser-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-transmit-mode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-clear-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-settings-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-preterminal-header-carries-the-actual-measured-wait-counter
  (implies (s03-physical-packet-header-state-p pre partial wait length core-busy sample-busy 0 0)
    (equal (s260-pin "wait_clocks" pre) wait))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths s260-pin
                                        car-cons cdr-cons (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (phase '(car (s03-service-sampler-state prior)))
       (row '(cadr (s03-service-sampler-state prior)))
       (core-busy '(car (s03-pre-head-saved-cursor prior)))
       (sampler-busy `(if (equal ,phase 0) 0 1))
       (partial '(acl2::tp-get :partial reference))
       (length '(len (acl2::tp-get :tape reference)))
       (wait `(s260-pin "wait_clocks" ,configured))
       (base
        `((equal (car pin) 1) (unsigned-byte-p 4 ,phase) (unsigned-byte-p 9 ,row)
          (not (and (equal ,phase 9) (equal ,row 511)))
          (bitp ,core-busy) (unsigned-byte-p 8 ,length)
          (s03-service-command-state-matches-reference-p prior reference)
          (s03-saved-parser-fields-defined-p prior)
          (s03-saved-transmit-state-matches-reference-p prior cursor nil)
          (acl2::s03-reference-settings-deadline-p reference)))
       (header `((s03-physical-packet-header-state-p ,configured ,partial ,wait ,length
                                                       ,core-busy ,sampler-busy 0 0)
                 (implies (equal (cadr ,partial) 3)
                   (equal ,wait (acl2::tp-get :wait reference))))))
    `(progn
       (local (defthmd s03-the-defined-before-completion-controls-yield-the-real-packet-header
         (implies (and ,@base) (and ,@header))
         :hints (("Goal"
                  :use ((:instance s03-the-preterminal-clock-reads-defined-sampler-controls-and-the-saved-core-busy-contact
                                   (pins pin) (common ,common))
                        (:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                                   (pins pin) (common ,common) (tx nil))
                        (:instance s03-the-physical-command-header-follows-from-related-defined-parser-fields-and-measured-controls
                                   (pins pin) (common ,common) (core-busy ,core-busy) (sample-busy ,sampler-busy)
                                   (done 0) (winner 0))
                        (:instance s03-the-preterminal-header-carries-the-actual-measured-wait-counter
                                   (pre ,configured) (partial ,partial) (length ,length)
                                   (wait (nth 5 (s03-saved-parser-and-counters prior)))
                                   (core-busy ,core-busy) (sample-busy ,sampler-busy)))
                  :in-theory (union-theories '(acl2::s03-reference-settings-deadline-p
                                               (:e unsigned-byte-p) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-preterminal-rtl-clock-derives-the-packet-header-and-clear-control
         (implies (and ,@base)
           (and ,@header
                (equal (s03-head-contact "cancel" ,pre)
                       (if (acl2::s03-sampled-reference-receives-clear-p reference) 1 0))))
         :hints (("Goal"
                  :use (s03-the-defined-before-completion-controls-yield-the-real-packet-header
                        (:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (pins pin) (common ,common) (sampled reference)
                                   (physical-wait ,wait) (core-busy ,core-busy) (sampler-busy ,sampler-busy)
                                   (done 0) (winner 0)))
                  :in-theory (union-theories '(s03-service-command-state-matches-reference-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
