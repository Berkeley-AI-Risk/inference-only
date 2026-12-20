(in-package "SV")

(include-book "head-model-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-greedy-fold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-head-model-basis (input-exp)
  (- input-exp 25))

(defun fq468-head-model-prefix (rank logits)
  (if (zp rank)
      nil
    (cons (nth (1- rank) logits)
          (fq468-head-model-prefix (1- rank) logits))))

(defund fq468-head-model-winner (xs input-exp image)
  (hc-first-maximum (fq468-head-model-prefix 4019 (fq468-head-model-logits xs input-exp image))
                    (fq468-head-model-basis input-exp)))
