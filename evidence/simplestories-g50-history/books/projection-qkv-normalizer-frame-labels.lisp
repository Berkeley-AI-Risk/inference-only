(in-package "SV")

(include-book "projection-native-normalizer-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-qkv-live-descriptor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defun fq468-qkv-descriptor-hold-prefix-induct (prefix k)
  (if (zp prefix)
      k
    (fq468-qkv-descriptor-hold-prefix-induct (1- prefix) (+ 2 k)))))

(local (defthm fq468-qkv-descriptor-hold-window-restricts-to-a-prefix
  (implies (and (natp prefix) (natp suffix)
                (fq468-qkv-descriptor-hold-window (+ prefix suffix) k envs outs))
           (fq468-qkv-descriptor-hold-window prefix k envs outs))
  :hints (("Goal" :induct (fq468-qkv-descriptor-hold-prefix-induct prefix k)
           :in-theory (disable fq468-qkv-descriptor-hold-clock))
          ("Subgoal *1/2" :expand ((fq468-qkv-descriptor-hold-window (+ prefix suffix) k envs outs))))))

(local (defthm fq468-native-wrapper-and-qkv-descriptor-read-the-same-rows
  (equal (fq468-projection-tile-pin 'rows (fq468-g50-projection-native-wrapper-view) k outs)
         (fourth (fq468-qkv-child-descriptor k outs)))
  :hints (("Goal" :in-theory (e/d (fq468-qkv-child-descriptor fq468-qkv-child-pin fq468-frame-buffer-pin
                                   fq468-projection-tile-pin fq468-g50-projection-native-wrapper-view)
                                  (lhs-eval-zx nth))))
  :rule-classes nil))

(defthm fq468-g50-normalizer-job-size-follows-the-live-qkv-descriptor
  (let* ((outs (fq468-outputs envs initst))
         (first (+ 2 offer))
         (start (+ first (* 2 age)))
         (exp (fq468-frame-buffer-pin (fq468-qkv-rms-source-fsm-output-map) 'activation-exponent offer outs))
         (rows (if (equal stage 1) 256 128)))
    (implies (and (natp n) (natp age) (natp offer)
                  (fq468-qkv-child-start-clock stage layer offer envs outs)
                  (unsigned-byte-p 8 exp)
                  (fq468-qkv-descriptor-hold-window (+ age n) first envs outs))
             (fq468-projection-native-normalizer-total-window n start rows outs)))
  :hints (("Goal"
           :induct (fq468-projection-native-normalizer-total-window
                    n (+ (+ 2 offer) (* 2 age)) (if (equal stage 1) 256 128) (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-qkv-child-start-clock fq468-frame-buffer-pin
                               fq468-qkv-child-descriptor fq468-qkv-descriptor-hold-window
                               fq468-projection-tile-pin fq468-g50-projection-native-wrapper-view
                               fq468-qkv-descriptor-hold-window-restricts-to-a-prefix)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-qkv-descriptor-hold-window-restricts-to-a-prefix
                   (prefix (+ age (1- n))) (suffix 1) (k (+ 2 offer)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-live-qkv-descriptor-follows-the-accepted-job
                   (age (+ age (1- n))))
                 (:instance fq468-native-wrapper-and-qkv-descriptor-read-the-same-rows
                   (k (+ (+ 2 offer) (* 2 (+ age (1- n))))) (outs (fq468-outputs envs initst))))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-indexed-model-row-record-has-its-model-index
  (equal (car (fq468-projection-model-row-record row xs stripes meta input-exp)) row)
  :hints (("Goal" :in-theory (enable fq468-projection-model-row-record)))))

(local (defthm fq468-model-row-records-append-for-normalizer-labels
  (and (equal (fq468-projection-model-row-records (append left right) xs stripes meta input-exp)
              (append (fq468-projection-model-row-records left xs stripes meta input-exp)
                      (fq468-projection-model-row-records right xs stripes meta input-exp)))
       (equal (len (fq468-projection-model-row-records left xs stripes meta input-exp))
              (len left)))
  :hints (("Goal" :induct (len left)))))

(local (defthm fq468-emit-row-prefix-length-for-normalizer-labels
  (equal (len (fq468-projection-emit-row-prefix count)) (nfix count))))

(local (defthm fq468-job-label-append-for-normalizer-cursor
  (equal (fq468-projection-label-job-rows (append left right) base total)
         (append (fq468-projection-label-job-rows left base total)
                 (fq468-projection-label-job-rows right base total)))))

(defthm fq468-projection-model-row-indices-agree-with-the-job-labels
  (let ((records (fq468-projection-model-row-records
                  (fq468-projection-emit-row-prefix count) xs stripes meta input-exp)))
    (implies (and (natp base) (posp total))
             (equal (fq468-projection-index-job-rows records base total)
                    (fq468-projection-label-job-rows records base total))))
  :hints (("Goal" :induct (fq468-projection-emit-row-prefix count)
           :in-theory (enable fq468-projection-label-job-row)))
  :rule-classes nil)

(defthm fq468-g50-qualified-model-group-has-absolute-normalizer-job-records
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (normalizer (fq468-projection-native-normalizer-view))
         (records (fq468-projection-model-row-records
                   (fq468-projection-emit-row-prefix count) xs stripes meta input-exp)))
    (implies (and (natp n) (natp k) (natp base) (posp total)
                  (equal (fq468-group-retirement-pin 'row-seen k outs) base)
                  (fq468-projection-native-normalizer-window n k envs outs)
                  (fq468-group-before-retirement-window n k envs outs)
                  (fq468-projection-native-normalizer-total-window n k total outs)
                  (equal (fq468-projection-normalizer-observed-rows n k engine normalizer outs) records))
             (equal (fq468-projection-normalizer-job-rows n k normalizer outs)
                    (fq468-projection-label-job-rows records base total))))
  :hints (("Goal" :use (fq468-g50-normalizer-job-indices-follow-the-accepted-result-cursor
                         fq468-projection-model-row-indices-agree-with-the-job-labels)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
