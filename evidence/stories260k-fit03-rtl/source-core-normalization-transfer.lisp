(in-package "SV")
(include-book "source-core-scratch-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-row-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-the-common-core-state-projection-equates-the-final-normalization-lanes
  (implies (and (unsigned-byte-p 6 lane)
                (equal (s03-closed-core-states-for-variant t sampled)
                       (s03-closed-core-states-for-variant nil greedy)))
    (equal (s03-physical-final-normalization-word lane sampled)
           (s03-physical-final-normalization-word lane greedy)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-matching-shared-core-saved-words-match-every-physical-scratch-bank-word
                            (description '("n" 16 64 6)) (address lane)))
           :in-theory (union-theories '(s03-physical-final-normalization-word unsigned-byte-p integer-range-p
                                        natp (:e posp) (:e member-equal) (:e car) (:e cdr) (:e expt))
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-a-matching-greedy-core-transfers-the-reference-normalization-to-the-physical-sampler-core
  (implies (and (equal (s03-closed-core-states-for-variant t sampled)
                       (s03-closed-core-states-for-variant nil greedy))
                (s03-physical-normalization-matches-reference-p greedy normalized tape))
    (s03-physical-normalization-matches-reference-p sampled normalized tape))
  :hints (("Goal"
           :use ((:instance s03-the-common-core-state-projection-equates-the-final-normalization-lanes
                            (lane (s03-physical-normalization-matches-reference-p-witness sampled normalized tape)))
                 (:instance s03-physical-normalization-matches-reference-p-necc
                            (prior greedy)
                            (lane (s03-physical-normalization-matches-reference-p-witness sampled normalized tape))))
           :expand ((s03-physical-normalization-matches-reference-p sampled normalized tape))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
