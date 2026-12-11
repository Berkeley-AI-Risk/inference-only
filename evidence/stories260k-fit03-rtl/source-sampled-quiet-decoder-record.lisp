(in-package "SV")
(include-book "source-sampled-quiet-idle-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-idle-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-quiet-idle-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-matched-parked-decoder-matches-rejected-packets-and-keeps-the-reference-computation-parked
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
    (implies (and (equal (car pins) 1) (true-listp tape)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :phase sampled))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) rx)
                  (s03-parser-prefix-p partial) (s03-settings-byte-list-p partial)
                  (implies (nth 6 rx) (unsigned-byte-p 8 (nth 6 rx)))
                  (s03-physical-packet-header-state-p configured partial physical-wait (len tape) 0 0 0 0)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (nth 1 actions) 0) (equal (nth 2 actions) 0)
                  (equal (nth 3 actions) 0) (equal (nth 4 actions) 0))
      (and (s03-sampled-clock-record-agrees-p rom record reference effects commit)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference))
           (implies (not (member-equal key '(:rx :tx :partial :wait)))
             (equal (acl2::tp-get key reference) (acl2::tp-get key sampled))))))
  :hints (("Goal"
           :use ((:instance s03-the-matched-idle-decoder-with-no-reference-command-has-no-physical-command-strobes
                            (common (s260-source-configuration)))
                 stories260k-fit03-a-parked-clock-with-a-rejected-or-incomplete-packet-matches-uart-and-no-work
                 s03-the-released-idle-reference-clock-without-a-command-keeps-every-computational-field)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
