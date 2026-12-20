(in-package "SV")

(include-book "projection-frame-group-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-result-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-frame-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-model-inputs" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "post-attention-rms-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "feedforward-silu-reference-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-o-normalizer-model-records (schedule layer frame code image)
  (fq468-projection-frame-model-rows (fq468-qkv-native-frame-groups schedule layer 3 0 image)
                                     0 256 frame (logext 8 code)))

(defund fq468-o-fitted-normalizer-model (records)
  (let ((scalars (fq468-projection-model-scalar-rows 256 0 records)))
    (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars))))

(defund fq468-gate-up-normalizer-model-records (schedule layer job frame code image)
  (fq468-projection-frame-model-rows (fq468-gate-up-native-frame-groups schedule layer job 0 image)
                                     0 682 frame (logext 8 code)))

(defund fq468-gate-up-normalized-model-frame (schedule layer job frame code image)
  (let* ((records (fq468-gate-up-normalizer-model-records schedule layer job frame code image))
         (scalars (fq468-projection-model-scalar-rows 682 0 records)))
    (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars))))

(defund fq468-post-rms-projection-model (schedule layer job frame image)
  (let ((rms (acl2::fq468-post-rms-reference layer frame image)))
    (fq468-gate-up-normalized-model-frame schedule layer job (cdr rms) (loghead 8 (car rms)) image)))

(defund fq468-silu-fit-model-records (records)
  (let ((scalars (fq468-projection-model-scalar-rows 682 0 records)))
    (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars))))

(defund fq468-down-normalizer-model-records (schedule layer frame exp image)
  (fq468-projection-frame-model-rows (fq468-down-native-frame-groups schedule layer 0 image)
                                     0 256 frame exp))

(defund fq468-down-fitted-normalizer-model (records)
  (let ((scalars (fq468-projection-model-scalar-rows 256 0 records)))
    (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars))))

(defund fq468-feedforward-down-records (gate-schedule up-schedule down-schedule layer frame image)
  (let* ((gate (fq468-post-rms-projection-model gate-schedule layer 4 frame image))
         (up (fq468-post-rms-projection-model up-schedule layer 5 frame image))
         (silu (fq468-silu-ordered-model-records 682 0 (cdr gate) (cdr up) (car gate) (car up) image))
         (fitted (fq468-silu-fit-model-records silu)))
    (fq468-down-normalizer-model-records down-schedule layer (cdr fitted) (car fitted) image)))
