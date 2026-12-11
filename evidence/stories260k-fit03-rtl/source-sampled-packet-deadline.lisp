(in-package "SV")
(include-book "source-packet-from-receiver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-reference-parser-only-reads-the-wait-counter-for-a-partial-settings-packet
  (implies (implies (equal (cadr partial) 3) (equal physical-wait reference-wait))
    (equal (acl2::ts-parse byte partial physical-wait)
           (acl2::ts-parse byte partial reference-wait)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-parse (:e eq) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
  (b* (((mv & pre &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (byte (nth 6 (s14-rx-decode receiver)))
       ((mv packet & &) (acl2::ts-parse byte partial reference-wait))
       (actions (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (s03-physical-packet-header-state-p pre partial physical-wait length core-busy sampler-busy done winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait reference-wait)))
      (equal actions (s03-reference-packet-command-effects packet length core-busy sampler-busy done winner))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-physical-packet-clock-uses-the-command-from-the-actual-uart-byte
                            (wait physical-wait))
                 (:instance s03-the-reference-parser-only-reads-the-wait-counter-for-a-partial-settings-packet
                            (byte (nth 6 (s14-rx-decode (s03-receiver-state prior))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
