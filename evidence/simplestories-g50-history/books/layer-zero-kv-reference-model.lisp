(in-package "SV")

(include-book "projection-qk-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-qkv-reference-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-reference-word-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-layer-zero-qkv-job-records (stage token image)
  (let ((normalized (acl2::ssv-rms-norm (acl2::ssv-embedding token image) image)))
    (fq468-qkv-model-job-rows (if (equal stage 1) 4 2) 0 0 (- stage 1)
                             (fq468-qkv-loaded-job-total stage) (cdr normalized) (car normalized) image)))

(defund fq468-layer-zero-reference-kv-frames (token position image)
  (let* ((keys (fq468-layer-zero-qkv-job-records 2 token image))
         (values (fq468-layer-zero-qkv-job-records 3 token image))
         (rotated (fq468-qk-modeled-rotary-records 2 keys position image)))
    (list (fq468-rotary-normalizer-oracle-result 128 rotated)
          (fq468-qkv-writeback-reference 128 values))))

(defund fq468-layer-zero-reference-kv-word (token position head slot image)
  (let ((frames (fq468-layer-zero-reference-kv-frames token position image)))
    (fq468-kv-pending-reference-word head slot
                                     (fq468-kv-model-source nil 0 (first frames))
                                     (fq468-kv-model-source nil 0 (second frames)))))
