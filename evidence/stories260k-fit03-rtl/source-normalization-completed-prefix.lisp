(in-package "SV")
(include-book "source-normalization-bank-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-row-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun-sk s03-normalization-prefix-matches-p (count prior normalized tape)
  (forall probe
    (implies (and (unsigned-byte-p 6 probe) (< probe count))
      (equal (s03-physical-final-normalization-word probe prior)
             (loghead 16 (acl2::tp-read (list :n probe) normalized (acl2::stories260k-fixed-rom) tape))))))

(defthm stories260k-fit03-a-final-normalization-clock-preserves-or-extends-the-completed-reference-lane-prefix
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (writing (and (equal pc 97) (equal age 7)))
       (count-next (if writing (1+ count) count))
       (retire (if (equal age (if (member-equal pc '(93 96)) 127 7)) 1 0)))
    (implies (and (natp count) (<= count 64)
                  (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98)
                  (unsigned-byte-p 7 age) (unsigned-byte-p 6 lane) (unsigned-byte-p 10 column)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                         (list pc age lane column 1 retire))
                  (s03-normalization-prefix-matches-p count prior normalized tape)
                  (implies writing
                    (and (equal lane count)
                         (equal (4vec-zero-ext 16 (s03-head-contact "result" pre))
                                (loghead 16 (acl2::tp-read (list :n lane) normalized
                                                         (acl2::stories260k-fixed-rom) tape))))))
      (s03-normalization-prefix-matches-p count-next next normalized tape)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-final-normalization-bank-is-written-only-on-a-retiring-saturation-clock
                            (probe (s03-normalization-prefix-matches-p-witness
                                     (if (and (equal pc 97) (equal age 7)) (1+ count) count)
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
                                     normalized tape)))
                 (:instance s03-normalization-prefix-matches-p-necc
                            (probe (s03-normalization-prefix-matches-p-witness
                                     (if (and (equal pc 97) (equal age 7)) (1+ count) count)
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
                                     normalized tape))))
           :expand ((:free (new-count saved) (s03-normalization-prefix-matches-p new-count saved normalized tape)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-physical-final-normalization-word s03-head-contact s03-work-edge
                            s03-source-edge-environment s03-normalization-prefix-matches-p
                            s03-normalization-prefix-matches-p-necc acl2::tp-read acl2::stories260k-fixed-rom))))
  :rule-classes nil)

(defthm stories260k-fit03-all-64-completed-final-normalization-lanes-establish-the-vocabulary-head-input-relation
  (implies (s03-normalization-prefix-matches-p 64 prior normalized tape)
    (s03-physical-normalization-matches-reference-p prior normalized tape))
  :hints (("Goal"
           :use ((:instance s03-normalization-prefix-matches-p-necc
                            (count 64)
                            (probe (s03-physical-normalization-matches-reference-p-witness prior normalized tape))))
           :expand ((s03-physical-normalization-matches-reference-p prior normalized tape))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-physical-final-normalization-word s03-normalization-prefix-matches-p
                            s03-normalization-prefix-matches-p-necc acl2::tp-read acl2::stories260k-fixed-rom))))
  :rule-classes nil)
