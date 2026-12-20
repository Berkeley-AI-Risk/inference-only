(in-package "SV")

(include-book "rotary-reference-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-model-inputs" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-rotary-normalizer-oracle-result (rows records)
  (let ((scalars (fq468-projection-model-scalar-rows rows 0 records)))
    (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars))))

(defund fq468-kv-oracle-output (records)
  (let ((scalars (fq468-projection-model-scalar-rows 128 0 records)))
    (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars))))

(defund fq468-key-rotary-model-records (projection-records position image)
  (fq468-rotary-model-frame-records 2 5 0 (fq468-kv-oracle-output projection-records) position image))
