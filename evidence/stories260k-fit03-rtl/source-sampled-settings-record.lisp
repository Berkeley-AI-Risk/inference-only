(in-package "SV")
(include-book "source-sampled-settings-seed-binding"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-settings-observed-install"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-transmit-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-physical-settings-reply-starts-the-version-two-frame
  (b* (((mv next pre post) (s03-trained-work-edge prior pins))
       (word (s03-reference-transmit-word (s03-transmit-command pre)))
       (cursor-next (s14-uart-ghost-next (s03-saved-transmitter prior) cursor word))
       (reply (list (acl2::tp-frame #x5a #x83 2) 0)))
    (implies (and (equal (car pins) 1)
                  (equal (s03-measured-paths *s03-packet-output-paths* pre) '(0 0 0 0 1 1 2 #x83))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil))
      (and (s03-saved-transmit-state-matches-reference-p next cursor-next reply)
           (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin reply)))))
  :hints (("Goal"
           :use ((:instance s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                            (common (s260-source-configuration)))
                 (:instance s03-the-work-clock-measures-the-binary-reset-input
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge (:e nth) (:e bitp) (:e equal) (:e unsigned-byte-p)
                                        (:e s03-packet-observable-effects))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-v2-matcher-accepts-one-exact-configuration-event
  (let ((events (list (list :set-seed edge seed initial))))
    (acl2::tp-v2-effects-okp events events))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-v2-effects-okp acl2::tp-v2-read-batch-p
                                        mv-nth car-cons cdr-cons endp (:e equal) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-settings-reply-pin-decodes-without-changing-its-binary-value
  (equal (s260-pin-word (acl2::tp-tx-pin tx) 1 nil) (acl2::tp-tx-pin tx))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-tx-pin (:e s260-pin-word))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reference-settings-record-has-the-seed-event-and-no-sample-commit
  (b* ((seed (acl2::ts-seed-bytes (nthcdr 3 (acl2::tp-get :partial sampled))))
       (initial (acl2::ts-initial seed))
       (settings-event (list (list :set-seed edge seed initial)))
       ((mv next events commit) (acl2::ts-cycle pins edge rom sampled)))
    (implies (and (equal (car pins) 1) (s03-reference-accepts-settings-p sampled))
      (and (equal (acl2::tp-get :tx next) (list (acl2::tp-frame #x5a #x83 2) 0))
           (equal (acl2::tp-get :seed next) seed)
           (equal (acl2::tp-get :rng next) initial)
           (equal events settings-event)
           (equal commit nil)
           (acl2::tp-v2-effects-okp settings-event settings-event))))
  :hints (("Goal"
           :use (s03-a-reference-settings-clock-installs-the-request-seed-and-replies-with-one-event
                 (:instance s03-the-v2-matcher-accepts-one-exact-configuration-event
                            (seed (acl2::ts-seed-bytes (nthcdr 3 (acl2::tp-get :partial sampled))))
                            (initial (acl2::ts-initial (acl2::ts-seed-bytes (nthcdr 3 (acl2::tp-get :partial sampled)))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-accepted-settings-frame-matches-the-observed-seed-update-and-reply
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       ((mv next record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference effects commit) (acl2::ts-cycle pins edge rom sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (receiver (s03-receiver-state prior))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1)
                  (s03-reference-accepts-settings-p sampled)
                  (s03-settings-byte-list-p partial)
                  (s03-pending-seed-carries-settings-bytes-p
                    (s03-settings-bytes-of-partial-packet partial) (s03-pending-settings-word prior))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial wait 0 0 0 0 winner)
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil))
      (and (s03-sampled-clock-record-agrees-p rom record reference effects commit)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference))
           (equal (s03-saved-seed-and-generator next)
                  (append (acl2::ts-initial (acl2::tp-get :seed reference)) (acl2::tp-get :rng reference))))))
  :hints (("Goal"
           :use ((:instance s03-a-released-reference-settings-command-drives-the-physical-seed-write-and-reply
                            (common (s260-source-configuration)))
                 (:instance s03-the-accepted-settings-checksum-reads-the-exact-sixteen-byte-reference-seed
                            (common (s260-source-configuration)))
                 s03-a-parked-source-clock-with-the-settings-strobe-installs-the-seed-and-records-only-the-update
                 s03-the-physical-settings-reply-starts-the-version-two-frame
                 s03-the-reference-settings-record-has-the-seed-event-and-no-sample-commit
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
           :in-theory (union-theories '(s03-trained-work-edge s03-sampled-clock-record-agrees-p
                                        s03-the-settings-reply-pin-decodes-without-changing-its-binary-value
                                        (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
