(in-package "SV")
(include-book "source-sampled-idle-no-write-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-record-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-transmit-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-zero-clear-and-seed-contacts-leave-no-released-control-marker
  (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                (equal (s260-pin "seed_write" pre) 0))
    (equal (s03-observed-sampler-command-effects pre post edge) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-sampler-command-effects binary-append
                                        (:e endp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-physical-tape-write-observer-is-empty-with-the-port-disabled
  (implies (equal (s260-pin '("tape_ram" . "CEA") pre) 0)
    (equal (s260-tape-row t pre post) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s260-tape-row s260-observed-lane (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-released-parked-clock-with-no-command-side-effects-emits-no-physical-events
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       ((mv & record &) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (and (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "seed_write" pre) 0) (equal (s260-pin "append_ok" pre) 0)
                  (equal (s260-pin "core_busy" pre) 0) (equal (s260-pin "sample_busy" pre) 0)
                  (equal (s260-pin "done" pre) 0))
      (equal (cadr record) nil)))
  :hints (("Goal"
           :use ((:instance s03-a-parked-clock-without-an-append-or-completion-has-no-score-or-tape-write
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 s03-the-parked-idle-source-clock-record-contains-only-command-and-tape-write-effects
                 (:instance s03-zero-clear-and-seed-contacts-leave-no-released-control-marker
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins))))
                 (:instance s03-the-physical-tape-write-observer-is-empty-with-the-port-disabled
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-trained-work-edge binary-append s260-effect-rows
                                        (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-a-rejected-or-incomplete-idle-packet-produces-no-reference-work
  (b* ((partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (byte (nth 6 (acl2::tp-get :rx sampled)))
       ((mv packet & &) (acl2::ts-parse byte partial wait))
       (tape (acl2::tp-get :tape sampled))
       (actions (s03-reference-packet-command-effects packet (len tape) 0 0 0 0))
       ((mv & effects commit) (acl2::ts-cycle pins edge rom sampled)))
    (implies (and (equal (car pins) 1) (true-listp tape)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :phase sampled))
                  (implies (and packet (not (eq packet :timeout))) (unsigned-byte-p 8 (cadr packet)))
                  (equal (nth 1 actions) 0) (equal (nth 2 actions) 0) (equal (nth 4 actions) 0))
      (and (equal effects nil) (equal commit nil))))
  :hints (("Goal"
           :use (s03-the-idle-released-reference-pin-clock-exposes-the-packet-reply-and-command-effects)
           :in-theory (union-theories '(s03-reference-idle-command-events (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-typed-parser-event-other-than-timeout-is-a-packet-list
  (b* (((mv packet & &) (acl2::ts-parse byte partial wait)))
    (implies (and packet (not (eq packet :timeout))) (consp packet)))
  :hints (("Goal" :in-theory (enable acl2::ts-parse) :do-not-induct t))))

(local (defthmd s03-a-defined-reference-uart-bit-keeps-its-observed-binary-word
  (equal (s260-pin-word (acl2::tp-tx-pin tx) 1 nil) (acl2::tp-tx-pin tx))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-tx-pin (:e s260-pin-word))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-parked-clock-with-a-rejected-or-incomplete-packet-matches-uart-and-no-work
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       ((mv next record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference effects commit) (acl2::ts-cycle pins edge rom sampled))
       (receiver (s03-receiver-state prior))
       (rx (acl2::tp-get :rx sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (tape (acl2::tp-get :tape sampled))
       ((mv packet & &) (acl2::ts-parse (nth 6 rx) partial wait))
       (actions (s03-reference-packet-command-effects packet (len tape) 0 0 0 0))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1) (equal (s260-pin "rst_n" pre) 1) (true-listp tape)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :phase sampled))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) rx)
                  (s03-parser-prefix-p partial) (s03-settings-byte-list-p partial)
                  (implies (nth 6 rx) (unsigned-byte-p 8 (nth 6 rx)))
                  (s03-physical-packet-header-state-p configured partial physical-wait (len tape) 0 0 0 0)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (s260-pin "clear" pre) 0) (equal (s260-pin "seed_write" pre) 0)
                  (equal (s260-pin "append_ok" pre) 0) (equal (s260-pin "done" pre) 0)
                  (equal (s260-pin "core_busy" pre) 0) (equal (s260-pin "sample_busy" pre) 0)
                  (equal (nth 1 actions) 0) (equal (nth 2 actions) 0)
                  (equal (nth 3 actions) 0) (equal (nth 4 actions) 0))
      (and (s03-sampled-clock-record-agrees-p rom record reference effects commit)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference)))))
  :hints (("Goal"
           :use ((:instance s03-a-released-idle-clock-with-matching-settings-deadline-drives-the-reference-next-uart-bit
                            (common (s260-source-configuration)))
                 s03-the-released-parked-clock-with-no-command-side-effects-emits-no-physical-events
                 s03-a-rejected-or-incomplete-idle-packet-produces-no-reference-work
                 (:instance s03-reference-parsing-preserves-a-defined-bounded-prefix-and-decodes-a-byte-opcode
                            (partial (acl2::tp-get :partial sampled))
                            (wait (acl2::tp-get :wait sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled))))
                 (:instance s03-a-typed-parser-event-other-than-timeout-is-a-packet-list
                            (partial (acl2::tp-get :partial sampled))
                            (wait (acl2::tp-get :wait sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled))))
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
           :in-theory (union-theories '(s03-sampled-clock-record-agrees-p s03-trained-work-edge
                                        s03-a-defined-reference-uart-bit-keeps-its-observed-binary-word
                                        (:e acl2::tp-v2-effects-okp) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
