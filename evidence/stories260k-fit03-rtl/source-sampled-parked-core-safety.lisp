(in-package "SV")
(include-book "source-sampled-parked-engine-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-exponential"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-transmitting-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-idle-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-fault-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-sampled-parked-core-safety-p (source)
  (and (equal (s03-core-saved-fault source) 0)
       (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider source))
       (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root source))
       (s03-saved-exponential-response-is-safe-p source)))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,work)) (next `(mv-nth 0 ,work))
       (base `((equal (car pin) 1) (s03-physical-core-engines-are-parked-p prior)
               (equal (s260-pin "clear" ,pre) 0))))
    `(progn
       (local (defthmd s03-the-released-parked-core-reads-quiet-physical-fault-and-control-contacts
         (implies (and ,@base)
           (and (equal (s03-head-contact "busy" ,pre) 0)
                (equal (s03-head-contact "rst_n" ,pre) 1)
                (equal (s03-head-contact "cancel" ,pre) 0)
                (equal (s03-measured-paths *s03-head-fault-output-paths* ,pre) '(0 0))))
         :hints (("Goal"
                  :use ((:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                                   (pins pin) (common ,common))
                        (:instance s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero (env ,env))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input (pins pin) (common ,common))
                        (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts (env ,env))
                        (:instance stories260k-fit03-an-idle-core-suppresses-live-issue-store-and-both-faults-on-the-physical-edge
                                   (env ,env)))
                  :in-theory (union-theories '(s03-head-contact s03-measured-paths s260-pin cons-equal
                                               car-cons cdr-cons (:e bitp) (:e s260-child-paths) (:e endp) (:e svar))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-uncancelled-parked-clock-keeps-the-fault-iterative-and-exponential-invariants
         (implies (and ,@base (s03-sampled-parked-core-safety-p prior))
           (s03-sampled-parked-core-safety-p ,next))
         :hints (("Goal"
                  :use (s03-the-released-parked-core-reads-quiet-physical-fault-and-control-contacts
                        (:instance stories260k-fit03-the-saved-core-fault-holds-on-released-edges-with-quiet-fault-checks
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-a-released-uncancelled-idle-core-preserves-every-typed-divider-and-root-word
                                   (pins pin) (common ,common) (engine :divider))
                        (:instance stories260k-fit03-a-released-uncancelled-idle-core-preserves-every-typed-divider-and-root-word
                                   (pins pin) (common ,common) (engine :root))
                        stories260k-fit03-the-parked-core-keeps-the-saved-exponential-response-invariant-on-released-service-clocks)
                  :in-theory (union-theories '(s03-sampled-parked-core-safety-p s03-trained-work-edge
                                               (:e member-equal) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
