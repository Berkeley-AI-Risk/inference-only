(in-package "SV")
(include-book "source-head-sampler-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-score-maximum"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-measured-score-stream-matches-logits-p (controls remaining ram rom tape)
  (if (endp controls) (zp remaining)
    (let ((ports (cddddr (car controls))))
      (if (equal (car ports) 1)
          (and (posp remaining)
               (equal (cadr ports) (- 512 remaining))
               (unsigned-byte-p 40 (caddr ports))
               (equal (logext 40 (caddr ports))
                      (acl2::tp-read (list :logit (- 512 remaining)) ram rom tape))
               (s03-measured-score-stream-matches-logits-p (cdr controls) (1- remaining) ram rom tape))
        (s03-measured-score-stream-matches-logits-p (cdr controls) remaining ram rom tape)))))

(defthm stories260k-fit03-the-measured-score-write-stream-with-the-reference-row-values-is-the-signed-reference-vector
  (let ((words (s03-sampler-observed-write-scores controls)))
    (implies (and (natp remaining)
                  (s03-measured-score-stream-matches-logits-p controls remaining ram rom tape))
      (and (equal (len words) remaining)
           (s03-score-words-p words)
           (equal (s03-signed-score-words words) (acl2::ts-read-logits remaining ram rom tape)))))
  :hints (("Goal" :induct (s03-measured-score-stream-matches-logits-p controls remaining ram rom tape)
           :in-theory (e/d (s03-measured-score-stream-matches-logits-p s03-sampler-observed-write-scores
                            s03-score-words-p s03-signed-score-words acl2::ts-read-logits len)
                           (acl2::tp-read logext unsigned-byte-p integer-range-p))))
  :rule-classes nil)
