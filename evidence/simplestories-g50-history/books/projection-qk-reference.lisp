(in-package "SV")

(include-book "projection-rotary-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-qkv-loaded-job-total (stage)
  (if (equal stage 1) 256 128))

(defund fq468-qkv-writeback-reference (rows records)
  (let ((scalars (fq468-projection-model-scalar-rows rows 0 records)))
    (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars))))

(defund fq468-qk-modeled-rotary-records (stage records position image)
  (let* ((heads (fq468-rotary-stage-heads (+ 3 stage)))
         (norm (fq468-qkv-writeback-reference (* 64 heads) records)))
    (fq468-rotary-model-frame-records heads (+ 3 stage) 0 norm position image)))
