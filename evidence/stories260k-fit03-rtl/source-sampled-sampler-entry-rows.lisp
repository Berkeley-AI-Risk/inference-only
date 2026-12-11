(in-package "SV")
(include-book "source-sampler-numerical-execution"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun-sk s03-reference-sampler-starts-with-the-signed-score-vector-p (sampled scores)
  (forall probe
    (implies (unsigned-byte-p 9 probe)
      (equal (acl2::ts-row probe sampled) (nth probe (s03-signed-score-words scores)))))
  :rewrite :direct)

(local (defun s03-index-into-the-remaining-score-run (probe row scores)
  (declare (xargs :measure (len scores)))
  (if (endp scores) (list probe row)
    (s03-index-into-the-remaining-score-run probe (1+ row) (cdr scores)))))

(local (defthmd s03-each-address-in-a-prepared-score-run-reads-the-recorded-word
  (implies (and (natp row) (natp probe) (<= row probe) (< probe (+ row (len scores)))
                (s03-read-unprocessed-scores-p scores row packed))
    (equal (s03-read-physical-sampler-row probe packed) (nth (- probe row) scores)))
  :hints (("Goal"
           :induct (s03-index-into-the-remaining-score-run probe row scores)
           :in-theory (e/d (s03-read-unprocessed-scores-p len nth) (s03-read-physical-sampler-row)))
          ("Subgoal *1/2"
           :cases ((equal probe row))))))

(local (defthmd s03-the-signed-score-vector-reads-a-pointwise-logext
  (implies (and (natp probe) (< probe (len scores)))
    (equal (nth probe (s03-signed-score-words scores)) (logext 40 (nth probe scores))))
  :hints (("Goal"
           :induct (nth probe scores)
           :in-theory (e/d (s03-signed-score-words len nth) (logext))))))

(local (defthmd s03-the-bounded-score-vector-has-unsigned-words-at-valid-addresses
  (implies (and (natp probe) (< probe (len scores)) (s03-bounded-score-words-p scores maximum))
    (unsigned-byte-p 40 (nth probe scores)))
  :hints (("Goal"
           :induct (nth probe scores)
           :in-theory (e/d (s03-bounded-score-words-p len nth) (unsigned-byte-p logext))))))

(local (defthmd s03-the-signed-score-at-an-in-range-address-recovers-the-original-forty-bit-word
  (implies (and (natp probe) (< probe (len scores)) (s03-bounded-score-words-p scores maximum))
    (equal (loghead 40 (nth probe (s03-signed-score-words scores))) (nth probe scores)))
  :hints (("Goal"
           :use (s03-the-signed-score-vector-reads-a-pointwise-logext
                 s03-the-bounded-score-vector-has-unsigned-words-at-valid-addresses)
           :in-theory (union-theories '(bitops::cancel-logext-under-loghead acl2::loghead-identity
                                        (:e nfix) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-prepared-physical-score-bank-and-the-same-signed-reference-scores-agree-at-all-512-rows
  (implies (and (s03-local-sampling-entry-p scores saved)
                (s03-reference-sampler-starts-with-the-signed-score-vector-p sampled scores))
    (s03-packed-sampler-rows-match-reference-p (nth 4 saved) sampled))
  :hints (("Goal"
           :expand ((s03-packed-sampler-rows-match-reference-p (nth 4 saved) sampled))
           :use ((:instance s03-reference-sampler-starts-with-the-signed-score-vector-p-necc
                            (probe (s03-packed-sampler-rows-match-reference-p-witness (nth 4 saved) sampled)))
                 (:instance s03-each-address-in-a-prepared-score-run-reads-the-recorded-word
                            (probe (s03-packed-sampler-rows-match-reference-p-witness (nth 4 saved) sampled))
                            (row 0) (packed (nth 4 saved)))
                 (:instance s03-the-signed-score-at-an-in-range-address-recovers-the-original-forty-bit-word
                            (probe (s03-packed-sampler-rows-match-reference-p-witness (nth 4 saved) sampled))
                            (maximum (nth 3 saved))))
           :in-theory (e/d (s03-local-sampling-entry-p s03-local-mass-pass-ready-p
                            unsigned-byte-p integer-range-p nth)
                           (s03-packed-sampler-rows-match-reference-p
                            s03-reference-sampler-starts-with-the-signed-score-vector-p
                            s03-read-physical-sampler-row s03-bounded-score-words-p
                            s03-read-unprocessed-scores-p s03-signed-score-words acl2::ts-row loghead logext
                            s03-typed-sampler-registers-p))
           :do-not '(preprocess)
           :do-not-induct t)))
