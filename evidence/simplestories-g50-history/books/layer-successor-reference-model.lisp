(in-package "SV")

(include-book "hidden-rms-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-qkv-reference-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-rotary-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-reference-word-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-successor-reference-query-records (layer frame position image)
  (let* ((rms (fq468-hidden-rms-reference (* 2 layer) frame image))
         (records (fq468-qkv-model-job-rows 4 0 layer 0 256 (cdr rms) (car rms) image))
         (scalars (fq468-projection-model-scalar-rows 256 0 records))
         (query (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars))))
    (fq468-rotary-model-frame-records 4 4 0 query position image)))

(defund fq468-successor-reference-kv-word (layer frame position head word image)
  (let* ((rms (fq468-hidden-rms-reference (* 2 layer) frame image))
         (keys (fq468-qkv-model-job-rows 2 0 layer 1 128 (cdr rms) (car rms) image))
         (values (fq468-qkv-model-job-rows 2 0 layer 2 128 (cdr rms) (car rms) image))
         (rotated (fq468-key-rotary-model-records keys position image))
         (key (fq468-rotary-normalizer-oracle-result 128 rotated))
         (value (fq468-kv-oracle-output values)))
    (fq468-kv-pending-reference-word head word
                                     (fq468-kv-model-source nil 0 key)
                                     (fq468-kv-model-source nil 0 value))))
