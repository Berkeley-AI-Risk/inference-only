(in-package "SV")
(include-book "source-final-normalization-clear-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-fast-slots"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-complete-fast-normalization-slot-preserves-activation-bank-agreement
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 pc 0 lane 0 0 0 pos pos)))
    (implies (and (member-equal pc '(90 91 92 94 95 97))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape))
      (s03-final-normalization-activation-bank-matches-p next ram rom tape)))
  :hints (("Goal"
           :expand ((s03-final-normalization-activation-bank-matches-p
                      (s03-service-state-after-pins pins prior common) ram rom tape))
           :use ((:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved prior)
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                    (s03-service-state-after-pins pins prior common) ram rom tape)))
                 (:instance s03-eight-released-fast-normalization-clocks-preserve-the-physical-activation-bank
                            (probe (s03-final-normalization-activation-bank-matches-p-witness
                                     (s03-service-state-after-pins pins prior common) ram rom tape))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-the-released-clear-scan-and-bias-prefix-prepares-the-reference-root-radicand
  (b* ((entry (list 1 0 90 0 lane 0 0 0 pos pos))
       (end (list 1 0 93 0 0 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (sum (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0))
       (radicand (acl2::s14-m1-op :mac 10737 sum 256)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 528)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape))
      (and (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) radicand)
           (unsigned-byte-p 45 radicand)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 8))
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 512) (pins (nthcdr 8 pins))
                            (prior (s03-service-state-after-pins (take 8 pins) prior common)))
                 (:instance stories260k-fit03-eight-released-clocks-of-the-final-clear-slot-prepare-the-square-scan-with-zero-sum
                            (pins (take 8 pins)))
                 (:instance s03-a-complete-fast-normalization-slot-preserves-activation-bank-agreement
                            (pc 90) (pins (take 8 pins)))
                 (:instance stories260k-fit03-the-released-final-square-scan-accumulates-the-entire-reference-activation-range-in-hardware
                            (lane 0) (n 64) (sum 0) (pins (take 512 (nthcdr 8 pins)))
                            (prior (s03-service-state-after-pins (take 8 pins) prior common)))
                 (:instance stories260k-fit03-eight-released-bias-or-scale-clocks-retire-the-reference-value-from-the-physical-scalar
                            (pc 92) (lane 0) (pins (nthcdr 512 (nthcdr 8 pins)))
                            (prior (s03-service-state-after-pins (take 512 (nthcdr 8 pins))
                                     (s03-service-state-after-pins (take 8 pins) prior common) common))
                            (operand (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0)))
                 (:instance s03-a-complete-fast-normalization-slot-preserves-activation-bank-agreement
                            (pc 92) (lane 0) (pins (nthcdr 512 (nthcdr 8 pins)))
                            (prior (s03-service-state-after-pins (take 512 (nthcdr 8 pins))
                                     (s03-service-state-after-pins (take 8 pins) prior common) common))))
           :in-theory (union-theories '(s03-final-square-scan-cursor s03-final-normalization-cursor-successor
                                        (:e acl2::s14-integer-between) (:e equal) (:e <) (:e member-equal)
                                        (:e natp) (:e binary-+) (:e binary-*) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
