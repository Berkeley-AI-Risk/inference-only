(in-package "SV")

(include-book "projection-native-wrapper-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-scale-image-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-projection-native-wrapper-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-wrapper-window (1- n) k envs outs)
         (fq468-projection-native-wrapper-inputs (+ k (* 2 (1- n))) envs outs))))

(defthm fq468-g50-native-wrapper-publishes-the-engine-result-history
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view)))
    (implies (fq468-projection-native-wrapper-window n k envs outs)
             (equal (fq468-projection-wrapper-observed-results n k engine wrapper outs)
                    (fq468-projection-scale-observed-results n k engine outs))))
  :hints (("Goal"
           :induct (fq468-projection-native-wrapper-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-native-wrapper-inputs
                               fq468-projection-wrapper-takes-result fq468-projection-scale-takes-result
                               fq468-projection-result-wrapper-record fq468-projection-scale-output-record))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-native-wrapper-and-engine-agree-on-every-result-transfer
                            (k (+ k (* 2 (1- n))))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-wrapper-receives-the-complete-modeled-projection-group
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (tiles (fq468-g50-projection-native-scale-tiles))
         (emit (+ k (* 2 (+ terminal 19))))
         (meta (acl2::ssv-region image base 8)))
    (implies (and (natp emit) (posp n) (posp lanes) (<= lanes 64)
                  (equal (fq468-projection-emit-count engine emit outs) 0)
                  (equal (fq468-projection-scale-captured-stages engine tiles emit outs) '(nil nil nil nil))
                  (fq468-projection-native-scale-window n emit lanes envs outs)
                  (fq468-projection-native-emit-output-window n emit lanes envs outs)
                  (fq468-projection-native-image-issue-window
                   n k terminal lanes metadata-start base group input-exp calendar xs stripes envs outs image)
                  (equal (len xs) 256) (equal (len stripes) 256)
                  (true-listp xs) (true-listp stripes) (fq468-projection-a16-list-p xs)
                  (equal (fq468-projection-engine-phase engine (+ emit (* 2 n)) outs) 5)
                  (fq468-projection-native-wrapper-window n emit envs outs))
             (equal (fq468-projection-wrapper-observed-results n emit engine wrapper outs)
                    (fq468-projection-model-row-records (fq468-projection-emit-row-prefix lanes)
                                                       xs stripes meta input-exp))))
  :hints (("Goal"
           :use (fq468-g50-native-ranked-and-authenticated-issues-retire-the-modeled-group
                 (:instance fq468-g50-native-wrapper-publishes-the-engine-result-history
                            (k (+ k (* 2 (+ terminal 19))))))
           :in-theory (disable fq468-outputs fq468-projection-emit-count fq468-projection-scale-captured-stages
                               fq468-projection-native-scale-window fq468-projection-native-emit-output-window
                               fq468-projection-native-image-issue-window fq468-projection-native-wrapper-window
                               fq468-projection-a16-list-p fq468-projection-engine-phase acl2::ssv-region
                               fq468-projection-wrapper-observed-results fq468-projection-scale-observed-results
                               fq468-projection-model-row-records fq468-projection-emit-row-prefix)
           :do-not-induct t))
  :rule-classes nil)
