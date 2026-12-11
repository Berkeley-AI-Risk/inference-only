(in-package "SV")
(include-book "source-pre-head-projection-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-five-released-projection-work-clocks-carry-the-matched-arguments-to-retirement
  (b* ((ready (list 1 0 pc 2 i j k ell pos limit))
       (common (s260-source-configuration))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment prior (car work-pins) common)))
       (held (s03-service-state-after-pins work-pins prior common))
       ((mv & retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common))))
    (implies (and (s14-progress-domain ready) (equal (s03-pre-head-saved-cursor prior) ready)
                  (s03-pre-head-projection-site-p pc) (equal (len work-pins) 5)
                  (s03-released-uncancelled-core-pin-prefix-p work-pins prior common)
                  (s03-trained-projection-issue-operands-match-p issue accumulator weight activation)
                  (integerp accumulator) (signed-byte-p 10 weight) (signed-byte-p 16 activation)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) (loghead 64 (+ accumulator (* weight activation)))))))
  :hints (("Goal"
           :use ((:instance s03-the-released-trained-projection-prefix-follows-the-actual-saved-cursor-and-pipeline-controls
                            (pins work-pins) (age 2) (common (s260-source-configuration)))
                 (:instance s03-the-trained-projection-registers-follow-the-measured-prefix-to-the-exact-accumulated-value
                            (pins work-pins) (age 2) (common (s260-source-configuration)))
                 (:instance s03-a-released-trained-projection-clock-exposes-the-actual-pipeline-and-store-contacts
                            (prior (s03-service-state-after-pins work-pins prior (s260-source-configuration)))
                            (pin retire-pin) (age 7) (common (s260-source-configuration)))
                 (:instance s03-the-trained-projection-retirement-port-reads-the-exact-saved-accumulated-value
                            (prior (s03-service-state-after-pins work-pins prior (s260-source-configuration)))
                            (pins retire-pin) (common (s260-source-configuration))))
           :in-theory (union-theories '((:e natp) (:e member-equal) (:e equal) (:e binary-+) (:e <)
                                        s03-trained-projection-stage-p car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
