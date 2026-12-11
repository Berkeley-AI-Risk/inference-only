(in-package "SV")
(include-book "source-layer-normalization-clear-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-released-layer-clear-and-square-scan-store-the-reference-sum-and-preserve-the-activations
  (b* ((entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (+ pc 2) 0 0 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (sum (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0)))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 520)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape))
      (and (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end)
           (equal (nth 0 (s03-normalization-scalars t next)) sum)
           (acl2::s14-integer-between sum 0 68719476736)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 8))
                 (:instance stories260k-fit03-eight-released-layer-clear-clocks-preserve-all-reference-activations-and-start-with-zero-sum
                            (pins (take 8 pins)))
                 (:instance stories260k-fit03-each-released-layer-square-scan-accumulates-the-reference-activation-range-in-the-physical-sum
                            (pc (1+ pc)) (lane 0) (n 64) (sum 0) (pins (nthcdr 8 pins))
                            (prior (s03-service-state-after-pins (take 8 pins) prior common))))
           :in-theory (union-theories '(s03-layer-square-scan-cursor (:e acl2::s14-integer-between)
                                        member-equal (:e equal) (:e <) (:e natp) (:e binary-+)
                                        (:e binary-*) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
