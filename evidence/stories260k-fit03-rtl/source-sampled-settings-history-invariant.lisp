(in-package "SV")
(include-book "source-sampled-settings-payload-agreement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-parsed-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-bus-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-transmit-mode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-saved-settings-payload-matches-reference-p (saved reference)
  (s03-pending-seed-carries-settings-bytes-p
    (s03-settings-bytes-of-partial-packet (acl2::tp-get :partial reference))
    (s03-pending-settings-word saved)))

(local (defthmd s03-the-pending-seed-observation-is-the-saved-word-around-the-configured-clock
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env)))
    (equal (s260-pin "pending_seed" pre) (s03-pending-settings-word prior)))
  :hints (("Goal"
           :use (s03-saving-and-sampling-the-settings-word-uses-the-same-physical-register
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("pending_seed")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                        (:e s03-known-measured-paths-p) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-saved-physical-pending-seed-always-fits-its-declared-four-state-width
  (s03-pending-seed-word-width-p (s03-pending-settings-word prior))
  :hints (("Goal"
           :use ((:instance s03-the-pending-seed-observation-is-the-saved-word-around-the-configured-clock
                            (pins '(0 0)) (common (s260-source-configuration)))
                 (:instance s03-the-measured-parser-winner-and-pending-seed-ports-have-their-declared-four-state-widths
                            (env (s03-source-edge-environment prior '(0 0) (s260-source-configuration)))))
           :in-theory (union-theories '(s03-pending-seed-word-width-p s260-pin 4vec-p-of-svex-env-lookup)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-cleared-reference-parser-and-every-source-pending-word-satisfy-the-payload-invariant
  (implies (equal (acl2::tp-get :partial reference) nil)
    (s03-saved-settings-payload-matches-reference-p saved reference))
  :hints (("Goal"
           :use ((:instance s03-the-saved-physical-pending-seed-always-fits-its-declared-four-state-width
                            (prior saved))
                 (:instance s03-an-empty-settings-payload-can-start-at-any-measured-width-seed-word
                            (word (s03-pending-settings-word saved))))
           :in-theory (union-theories '(s03-saved-settings-payload-matches-reference-p
                                        (:e s03-settings-bytes-of-partial-packet))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-an-asserted-reset-clock-initializes-the-settings-payload-invariant
  (b* (((mv next & &) (s03-configured-source-edge prior pins common))
       ((mv reference-next & &) (acl2::ts-cycle pins edge rom reference)))
    (implies (equal (car pins) 0)
      (s03-saved-settings-payload-matches-reference-p next reference-next)))
  :hints (("Goal"
           :use ((:instance s03-a-cleared-reference-parser-and-every-source-pending-word-satisfy-the-payload-invariant
                            (saved (mv-nth 0 (s03-configured-source-edge prior pins common)))
                            (reference (acl2::ts-reset))))
           :in-theory (union-theories '(acl2::ts-cycle mv-nth car-cons cdr-cons
                                        (:e acl2::ts-reset) (:e acl2::tp-get) (:e equal) (:e eql) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-received-reference-byte-is-nil-or-eight-bits
  (implies (and (equal (car pins) 1)
                (s14-rxp (s03-receiver-state prior))
                (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx reference)))
    (or (null (nth 6 (acl2::tp-get :rx reference)))
        (unsigned-byte-p 8 (nth 6 (acl2::tp-get :rx reference)))))
  :hints (("Goal"
           :use stories260k-fit03-the-physical-parser-receives-the-byte-from-the-reference-equivalent-uart-state
           :in-theory (union-theories '(car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-a-released-receiving-clock-preserves-the-settings-payload-invariant
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       ((mv reference-next & &) (acl2::ts-cycle pins edge rom reference))
       (partial (acl2::tp-get :partial reference))
       (ref-wait (acl2::tp-get :wait reference))
       (receiver (s03-receiver-state prior)))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx reference))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx reference))
                  (s03-parser-prefix-p partial)
                  (s03-parser-inputs-defined-at-clock-p pre)
                  (s03-physical-packet-header-state-p pre partial physical-wait length core-busy sampler-busy done winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait ref-wait))
                  (s03-saved-settings-payload-matches-reference-p prior reference))
      (s03-saved-settings-payload-matches-reference-p next reference-next)))
  :hints (("Goal"
           :use ((:instance s03-the-reference-cycle-saves-the-parser-result-unless-the-sampler-commits
                            (sampled reference))
                 s03-the-received-reference-byte-is-nil-or-eight-bits
                 (:instance s03-the-reference-parser-only-reads-the-wait-counter-for-a-partial-settings-packet
                            (byte (nth 6 (acl2::tp-get :rx reference)))
                            (partial (acl2::tp-get :partial reference))
                            (reference-wait (acl2::tp-get :wait reference)))
                 (:instance s03-the-physical-settings-register-and-reference-parser-keep-the-same-received-payload-prefix
                            (partial (acl2::tp-get :partial reference)) (wait physical-wait))
                 (:instance s03-a-cleared-reference-parser-and-every-source-pending-word-satisfy-the-payload-invariant
                            (saved (mv-nth 0 (s03-configured-source-edge prior pins common)))
                            (reference (mv-nth 0 (acl2::ts-cycle pins edge rom reference)))))
           :in-theory (union-theories '(s03-saved-settings-payload-matches-reference-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-a-parser-clock-with-transmitter-busy-captures-no-settings-byte
  (implies (equal (s260-pin "sending" pre) 1)
    (equal (s03-settings-byte-captured-on-edge (s03-measured-paths *s03-settings-contact-paths* pre))
           nil))
  :hints (("Goal"
           :in-theory (union-theories '(s03-settings-byte-captured-on-edge s03-settings-captures-byte-p
                                        s03-measured-paths s260-pin car-cons cdr-cons
                                        (:e equal) (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-reference-transmitting-clock-leaves-the-parser-prefix-unchanged
  (implies (and (equal (car pins) 1) (acl2::tp-get :tx reference))
    (equal (acl2::tp-get :partial (mv-nth 0 (acl2::ts-cycle pins edge rom reference)))
           (acl2::tp-get :partial reference)))
  :hints (("Goal"
           :in-theory (e/d (acl2::ts-cycle acl2::tp-get acl2::tp-set)
                           (acl2::tp-rx acl2::tp-tx-advance))
           :do-not-induct t))))

(defthmd s03-a-released-transmitting-clock-preserves-the-settings-payload-invariant
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       ((mv reference-next & &) (acl2::ts-cycle pins edge rom reference))
       (tx (acl2::tp-get :tx reference)))
    (implies (and (equal (car pins) 1) tx
                  (s03-saved-transmit-state-matches-reference-p prior cursor tx)
                  (s03-parser-inputs-defined-at-clock-p pre)
                  (s03-saved-settings-payload-matches-reference-p prior reference))
      (s03-saved-settings-payload-matches-reference-p next reference-next)))
  :hints (("Goal"
           :use ((:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                            (tx (acl2::tp-get :tx reference)))
                 (:instance s03-a-parser-clock-with-transmitter-busy-captures-no-settings-byte
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 s03-the-typed-physical-parser-clock-updates-the-saved-settings-word-by-its-measured-capture
                 s03-a-reference-transmitting-clock-leaves-the-parser-prefix-unchanged)
           :in-theory (union-theories '(s03-saved-settings-payload-matches-reference-p
                                        s03-seed-payload-capture 4vec-fix-of-4vec (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
