(in-package "SV")

(include-book "projection-native-wrapper-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-input" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-input-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-native-normalizer-view ()
  (fq468-projection-rename-probes
   '((input-valid . norm-valid) (input-ready . ny-seen) (input-row . norm-row)
     (input-raw . norm-raw) (input-exponent . norm-exp) (input-last . norm-last))
   (fq468-projection-sink-ports-fsm-output-map)))

(defund fq468-projection-native-normalizer-inputs (k envs outs)
  (let ((sink (fq468-projection-sink-ports-fsm-output-map))
        (normalizer (fq468-projection-native-normalizer-view))
        (wrapper (fq468-g50-projection-native-wrapper-view)))
    (and (fq468-projection-native-wrapper-inputs k envs outs)
         (fq468-clock (fq468-projection-sink-ports-fsm-constraints) k envs outs)
         (equal (fq468-projection-tile-pin 'phase-seen sink k outs) 2)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'fault-seen sink k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'clear-seen sink k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'input-ready normalizer k outs))
         (implies (equal (fq468-projection-tile-pin 'result-valid wrapper k outs) 1)
                  (<= (fq468-projection-tile-pin 'rows wrapper k outs) 1024)))))

(local (defthm fq468-native-normalizer-low-sample-has-no-overrides
  (implies (and (natp k) (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-native-wrapper-provides-the-normalizer-result-widths
  (let* ((outs (fq468-outputs envs initst))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (valid (fq468-projection-tile-pin 'result-valid wrapper k outs))
         (row (fq468-projection-tile-pin 'result-row wrapper k outs)))
    (implies (fq468-projection-native-normalizer-inputs k envs outs)
             (and (unsigned-byte-p 1 valid)
                  (implies (equal valid 1)
                           (and (unsigned-byte-p 10 row)
                                (unsigned-byte-p 50 (fq468-projection-tile-pin 'result-raw wrapper k outs))
                                (unsigned-byte-p 8 (fq468-projection-tile-pin 'result-exponent wrapper k outs))
                                (unsigned-byte-p 1 (fq468-projection-tile-pin 'result-last wrapper k outs)))))))
  :hints (("Goal"
           :use (fq468-g50-native-wrapper-on-a-live-offer-uses-the-exact-row-guard
                 fq468-g50-native-wrapper-on-an-empty-offer-holds-valid-low-without-reading-stale-tags)
           :in-theory (e/d (fq468-projection-native-normalizer-inputs fq468-projection-native-wrapper-inputs
                            fq468-projection-native-wrapper-matching-tag-p unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-clock fq468-projection-tile-pin
                            fq468-projection-result-wrapper-record fq468-projection-scale-output-record
                            fq468-g50-projection-native-wrapper-view fq468-g50-projection-native-postscale-view
                            fq468-projection-sink-ports-fsm-output-map))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-native-ordinary-projection-transfers-the-same-row-to-the-normalizer
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (normalizer (fq468-projection-native-normalizer-view))
         (take (fq468-projection-normalizer-takes-row normalizer k outs)))
    (implies (fq468-projection-native-normalizer-inputs k envs outs)
             (and (equal take (fq468-projection-wrapper-takes-result wrapper k outs))
                  (implies take
                           (and (equal (fq468-projection-tile-pin 'input-row normalizer k outs)
                                       (fq468-projection-tile-pin 'result-row wrapper k outs))
                                (equal (fq468-projection-tile-pin 'input-last normalizer k outs)
                                       (fq468-projection-tile-pin 'result-last wrapper k outs))
                                (equal (fq468-projection-normalizer-observed-row engine normalizer k outs)
                                       (fq468-projection-result-wrapper-record engine wrapper k outs)))))))
  :hints (("Goal"
           :use (fq468-native-wrapper-provides-the-normalizer-result-widths
                 fq468-native-normalizer-low-sample-has-no-overrides
                 (:instance fq468-g50-ordinary-projection-routes-the-handshake-without-a-payload-premise
                            (base-cycle k))
                 (:instance fq468-g50-live-ordinary-projection-routes-the-row-data-and-tag (base-cycle k)))
           :in-theory (e/d (fq468-projection-native-normalizer-inputs fq468-projection-native-normalizer-view
                            fq468-g50-projection-native-wrapper-view fq468-projection-sink-ports-fsm-output-map
                            fq468-projection-result-wrapper-ports-fsm-output-map fq468-projection-tile-pin
                            fq468-projection-normalizer-takes-row fq468-projection-wrapper-takes-result
                            fq468-projection-normalizer-observed-row fq468-projection-result-wrapper-record
                            fq468-clock fq468-outputs acl2::loghead-identity)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            unsigned-byte-p logext loghead lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval
                            acl2::take-of-1 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-native-normalizer-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-normalizer-window (1- n) k envs outs)
         (fq468-projection-native-normalizer-inputs (+ k (* 2 (1- n))) envs outs))))

(local (defthm fq468-native-normalizer-window-includes-the-wrapper-window
  (implies (fq468-projection-native-normalizer-window n k envs outs)
           (fq468-projection-native-wrapper-window n k envs outs))
  :hints (("Goal" :induct (fq468-projection-native-normalizer-window n k envs outs)
           :in-theory (enable fq468-projection-native-normalizer-inputs)))))

(defthm fq468-g50-native-normalizer-receives-the-ordered-wrapper-history
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (normalizer (fq468-projection-native-normalizer-view)))
    (implies (fq468-projection-native-normalizer-window n k envs outs)
             (equal (fq468-projection-normalizer-observed-rows n k engine normalizer outs)
                    (fq468-projection-wrapper-observed-results n k engine wrapper outs))))
  :hints (("Goal"
           :induct (fq468-projection-native-normalizer-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-native-normalizer-inputs
                               fq468-projection-wrapper-takes-result fq468-projection-normalizer-takes-row
                               fq468-projection-result-wrapper-record fq468-projection-normalizer-observed-row))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-native-ordinary-projection-transfers-the-same-row-to-the-normalizer
                            (k (+ k (* 2 (1- n))))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-normalizer-receives-the-complete-modeled-projection-group
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (normalizer (fq468-projection-native-normalizer-view))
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
                  (fq468-projection-native-normalizer-window n emit envs outs))
             (equal (fq468-projection-normalizer-observed-rows n emit engine normalizer outs)
                    (fq468-projection-model-row-records (fq468-projection-emit-row-prefix lanes)
                                                       xs stripes meta input-exp))))
  :hints (("Goal"
           :use (fq468-g50-native-wrapper-receives-the-complete-modeled-projection-group
                 (:instance fq468-g50-native-normalizer-receives-the-ordered-wrapper-history
                            (k (+ k (* 2 (+ terminal 19))))))
           :in-theory (disable fq468-outputs fq468-projection-emit-count fq468-projection-scale-captured-stages
                               fq468-projection-native-scale-window fq468-projection-native-emit-output-window
                               fq468-projection-native-image-issue-window fq468-projection-native-normalizer-window
                               fq468-projection-a16-list-p fq468-projection-engine-phase acl2::ssv-region
                               fq468-projection-wrapper-observed-results fq468-projection-normalizer-observed-rows
                               fq468-projection-model-row-records fq468-projection-emit-row-prefix)
           :do-not-induct t))
  :rule-classes nil)
