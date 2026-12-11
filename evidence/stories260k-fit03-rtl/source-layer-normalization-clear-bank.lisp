(in-package "SV")
(include-book "source-layer-normalization-clear-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-activation-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-two-physical-layer-clear-slots-decode-to-copy
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 pos)
                (member-equal pc '(2 59)))
    (equal (car (s14-progress-decode pc pos)) 0))
  :rule-classes nil))

(local (defthmd s03-an-in-layer-clear-opcode-uses-neither-an-iterative-engine-nor-the-x-bank
  (implies (and (member-equal pc '(2 59)) (unsigned-byte-p 7 pos))
    (and (< pc 98) (not (member-equal pc '(1 58 89)))
         (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11)))))
  :hints (("Goal"
           :use s03-the-two-physical-layer-clear-slots-decode-to-copy
           :in-theory (union-theories '(member-equal unsigned-byte-p integer-range-p
                                        (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-physical-normalization-sum-is-the-second-saved-scalar
  (equal (nth 0 (s03-normalization-scalars t saved))
         (nth 1 (s03-saved-scalar-words t saved)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-normalization-scalars nth car-cons (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-active-layer-clear-cursor-has-a-seven-bit-position
  (implies (s14-progress-domain (list 1 0 pc 0 0 0 0 ell pos limit))
    (unsigned-byte-p 7 pos))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 0 0 0 ell pos limit))))
           :in-theory (union-theories '(len true-listp nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-eight-released-layer-clear-clocks-preserve-all-reference-activations-and-start-with-zero-sum
  (b* ((entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (1+ pc) 0 0 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape))
      (and (equal (nth 0 (s03-normalization-scalars t next)) 0)
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape))))
  :hints (("Goal"
           :expand ((s03-final-normalization-activation-bank-matches-p
                      (s03-service-state-after-pins pins prior common) ram rom tape))
           :use (s03-an-in-layer-clear-opcode-uses-neither-an-iterative-engine-nor-the-x-bank
                 s03-an-active-layer-clear-cursor-has-a-seven-bit-position
                 (:instance s03-the-physical-normalization-sum-is-the-second-saved-scalar
                            (saved (s03-service-state-after-pins pins prior common)))
                 stories260k-fit03-eight-released-layer-clear-clocks-start-the-square-scan-with-a-zero-physical-sum
                 (:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved prior)
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                    (s03-service-state-after-pins pins prior common) ram rom tape)))
                 (:instance stories260k-fit03-a-released-fast-slot-without-an-x-destination-frames-the-physical-activation-bank
                            (age 0) (lane 0)
                            (probe (s03-final-normalization-activation-bank-matches-p-witness
                                     (s03-service-state-after-pins pins prior common) ram rom tape))))
           :in-theory (union-theories '(member-equal (:e <) (:e equal) (:e natp) (:e zp) (:e binary-+)
                                        (:e unsigned-byte-p) (:e integer-range-p) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
