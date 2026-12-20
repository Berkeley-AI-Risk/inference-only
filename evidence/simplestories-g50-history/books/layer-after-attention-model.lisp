(in-package "SV")

(include-book "layer-projection-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "residual-reference-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/repeat" :dir :system))

(defund fq468-layer-post-attention-reference (hidden hidden-exp o-records)
  (let ((branch (fq468-o-fitted-normalizer-model o-records)))
    (fq468-residual-reference-hidden-result hidden (cdr branch) hidden-exp (car branch))))

(defund fq468-layer-reference-after-attention (layer hidden hidden-exp o-frame o-code image)
  (let* ((records (fq468-o-normalizer-model-records (acl2::repeat 4 nil) layer o-frame o-code image))
         (frame (fq468-layer-post-attention-reference hidden hidden-exp records))
         (down (fq468-feedforward-down-records
                (acl2::repeat 11 nil) (acl2::repeat 11 nil) (acl2::repeat 4 nil) layer frame image))
         (branch (fq468-down-fitted-normalizer-model down)))
    (fq468-residual-reference-hidden-result (cdr frame) (cdr branch) (car frame) (car branch))))
