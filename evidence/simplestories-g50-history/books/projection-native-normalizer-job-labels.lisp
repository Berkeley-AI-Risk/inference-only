(in-package "SV")

(include-book "projection-native-normalizer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-absolute" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-native-projection-labeling-appends
  (equal (fq468-projection-label-job-rows (append earlier later) base total)
         (append (fq468-projection-label-job-rows earlier base total)
                 (fq468-projection-label-job-rows later base total)))))

(local (defthm fq468-native-projection-one-bit-cases
  (implies (unsigned-byte-p 1 value)
           (or (equal value 0) (equal value 1)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-native-normalizer-accepted-row-has-its-physical-job-end
  (let* ((outs (fq468-outputs envs initst))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (normalizer (fq468-projection-native-normalizer-view))
         (row (fq468-projection-tile-pin 'input-row normalizer k outs))
         (total (fq468-projection-tile-pin 'rows wrapper k outs)))
    (implies (and (fq468-projection-native-normalizer-inputs k envs outs)
                  (fq468-projection-normalizer-takes-row normalizer k outs))
             (and (integerp row)
                  (equal (fq468-projection-tile-pin 'input-last normalizer k outs)
                         (if (equal (+ 1 row) total) 1 0)))))
  :hints (("Goal"
           :use (fq468-g50-native-ordinary-projection-transfers-the-same-row-to-the-normalizer
                 fq468-g50-native-wrapper-on-a-live-offer-uses-the-exact-row-guard
                 fq468-g50-native-wrapper-on-an-empty-offer-holds-valid-low-without-reading-stale-tags
                 (:instance fq468-native-projection-one-bit-cases
                   (value (fq468-projection-tile-pin 'result-valid
                            (fq468-g50-projection-native-postscale-view) k (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(fq468-projection-native-normalizer-inputs
                          fq468-projection-native-wrapper-inputs
                          fq468-projection-wrapper-takes-result
                          integer-range-p unsigned-byte-p
                          (:executable-counterpart expt)))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-native-normalizer-transfer-has-the-wrapper-job-label
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (normalizer (fq468-projection-native-normalizer-view)))
    (implies (and (integerp base) (integerp total)
                  (fq468-projection-native-normalizer-inputs k envs outs)
                  (fq468-projection-normalizer-takes-row normalizer k outs)
                  (equal (fq468-projection-tile-pin 'row-base engine k outs) base)
                  (equal (fq468-projection-tile-pin 'rows wrapper k outs) total))
             (equal (fq468-projection-normalizer-job-row normalizer k outs)
                    (fq468-projection-label-job-row
                     (fq468-projection-normalizer-observed-row engine normalizer k outs) base total))))
  :hints (("Goal"
           :use (fq468-native-normalizer-accepted-row-has-its-physical-job-end)
           :in-theory (e/d (fq468-projection-normalizer-job-row
                            fq468-projection-normalizer-observed-row
                            fq468-projection-label-job-row)
                           (fq468-outputs fq468-projection-tile-pin
                            fq468-projection-native-normalizer-view
                            fq468-g50-projection-native-wrapper-view
                            fq468-g50-projection-native-postscale-view
                            fq468-projection-normalizer-takes-row
                            fq468-projection-native-normalizer-inputs logext))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-native-normalizer-keeps-the-absolute-job-labels
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (normalizer (fq468-projection-native-normalizer-view)))
    (implies (and (natp base) (posp total)
                  (fq468-projection-native-normalizer-window n k envs outs)
                  (fq468-projection-normalizer-group-label-window n k base total engine wrapper normalizer outs))
             (equal (fq468-projection-normalizer-job-rows n k normalizer outs)
                    (fq468-projection-label-job-rows
                     (fq468-projection-normalizer-observed-rows n k engine normalizer outs) base total))))
  :hints (("Goal"
           :induct (fq468-projection-native-normalizer-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-native-normalizer-inputs
                               fq468-projection-normalizer-takes-row fq468-projection-normalizer-job-row
                               fq468-projection-normalizer-observed-row fq468-projection-label-job-row))
          ("Subgoal *1/2"
           :use ((:instance fq468-native-normalizer-transfer-has-the-wrapper-job-label
                            (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)
