(in-package "SV")
(include-book "source-layer-normalization-cleared-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-bias-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-528-released-layer-clear-square-and-bias-clocks-prepare-the-reference-radicand
  (b* ((entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (+ pc 3) 0 0 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (sum (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0))
       (radicand (acl2::s14-m1-op :mac 10737 sum 256)))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 528)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) radicand)
           (unsigned-byte-p 45 radicand)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 520))
                 (:instance stories260k-fit03-the-released-layer-clear-and-square-scan-store-the-reference-sum-and-preserve-the-activations
                            (pins (take 520 pins)))
                 (:instance stories260k-fit03-eight-released-layer-bias-clocks-prepare-the-reference-radicand-and-frame-the-activation-bank
                            (pins (nthcdr 520 pins)) (pc (+ pc 2)) (probe 0)
                            (prior (s03-service-state-after-pins (take 520 pins) prior common))
                            (sum (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0)))
                 (:instance stories260k-fit03-eight-released-layer-bias-clocks-prepare-the-reference-radicand-and-frame-the-activation-bank
                            (pins (nthcdr 520 pins)) (pc (+ pc 2))
                            (prior (s03-service-state-after-pins (take 520 pins) prior common))
                            (probe (s03-final-normalization-activation-bank-matches-p-witness
                                     (s03-service-state-after-pins pins prior common) ram rom tape))
                            (sum (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0)))
                 (:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved (s03-service-state-after-pins (take 520 pins) prior common))
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                    (s03-service-state-after-pins pins prior common) ram rom tape))))
           :expand ((s03-final-normalization-activation-bank-matches-p
                      (s03-service-state-after-pins pins prior common) ram rom tape))
           :in-theory (union-theories '(member-equal (:e natp) (:e <) (:e equal) (:e binary-+)
                                        (:e unary--) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
