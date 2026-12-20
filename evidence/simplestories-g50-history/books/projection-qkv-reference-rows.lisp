(in-package "SV")

(include-book "projection-result-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-absolute" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-group-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-qkv-model-group-records (layer job group frame input-exp image)
  (fq468-projection-model-row-records
   (fq468-projection-emit-row-prefix 64) frame
   (acl2::ssv-stripes image (fq468-fixed-projection-weight-base layer job group))
   (acl2::ssv-region image (fq468-fixed-projection-meta-base layer job group) 8)
   input-exp))

(defun fq468-qkv-model-job-rows (groups group layer job total frame input-exp image)
  (if (zp groups)
      nil
    (append (fq468-projection-label-job-rows
             (fq468-qkv-model-group-records layer job group frame input-exp image) (* 64 group) total)
            (fq468-qkv-model-job-rows (1- groups) (+ 1 group) layer job total frame input-exp image))))
