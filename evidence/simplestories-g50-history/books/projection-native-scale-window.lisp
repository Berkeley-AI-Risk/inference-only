(in-package "SV")

(include-book "projection-native-scale-slot-zero" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-scale-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-result-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-native-scale-selected-tile-is-one-of-four
  (implies (unsigned-byte-p 2 tile)
           (or (equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3)))
  :hints (("Goal" :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-projection-native-scale-hidden-input-slots-are-empty
  (let ((captured (fq468-projection-scale-captured-stages view tiles k outs)))
    (and (implies (not (fq468-projection-scale-valid 0 view k outs)) (not (nth 0 captured)))
         (implies (not (fq468-projection-scale-valid 1 view k outs)) (not (nth 1 captured)))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-scale-captured-stages nth)
                                   (fq468-projection-scale-valid fq468-projection-scale-tile-data
                                    fq468-projection-tile-pin logext))))
  :rule-classes nil))

(local (defthm fq468-projection-native-scale-advance-splits-the-selected-dot-and-metadata
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (tiles (fq468-g50-projection-native-scale-tiles)))
    (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                  (fq468-projection-scale-advance view k outs)
                  (implies (fq468-projection-scale-valid 0 view k outs)
                           (fq468-projection-native-scale-selection-defined k outs)))
             (equal (nth 1 (fq468-projection-scale-captured-stages view tiles (+ 2 k) outs))
                    (fq468-projection-scale-split-operands
                     (nth 0 (fq468-projection-scale-captured-stages view tiles k outs))))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-validity-follows-each-issued-or-held-slot
                 fq468-g50-native-scale-advance-splits-tile-0-dot-and-metadata
                 fq468-g50-native-scale-advance-splits-tile-1-dot-and-metadata
                 fq468-g50-native-scale-advance-splits-tile-2-dot-and-metadata
                 fq468-g50-native-scale-advance-splits-tile-3-dot-and-metadata
                 (:instance fq468-projection-native-scale-selected-tile-is-one-of-four
                            (tile (fq468-projection-tile-pin 'selected-tile (fq468-g50-projection-native-postscale-view)
                                                             k (fq468-outputs envs initst))))
                 (:instance fq468-projection-native-scale-hidden-input-slots-are-empty
                            (view (fq468-g50-projection-native-postscale-view)) (tiles (fq468-g50-projection-native-scale-tiles))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-native-scale-hidden-input-slots-are-empty
                            (view (fq468-g50-projection-native-postscale-view)) (tiles (fq468-g50-projection-native-scale-tiles))
                            (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-native-scale-selection-defined fq468-projection-scale-split-operands)
                           (fq468-outputs fq468-projection-native-emit-inputs fq468-projection-scale-tile-data
                            fq468-projection-scale-valid fq468-projection-scale-advance fq468-projection-tile-pin
                            fq468-projection-scale-captured-stages unsigned-byte-p loghead logtail logext nth))
           :do-not-induct t))
  :rule-classes nil))

(defund fq468-projection-native-scale-inputs (lanes k envs outs)
  (let ((view (fq468-g50-projection-native-postscale-view)))
    (and (fq468-projection-native-emit-inputs lanes k envs outs)
         (implies (fq468-projection-scale-valid 0 view k outs)
                  (fq468-projection-native-scale-selection-defined k outs))
         (implies (fq468-projection-scale-valid 1 view k outs)
                  (fq468-projection-native-scale-operands-defined k outs))
         (implies (fq468-projection-scale-valid 2 view k outs)
                  (fq468-projection-native-scale-products-defined k outs))
         (implies (fq468-projection-scale-valid 3 view k outs)
                  (fq468-projection-native-scale-result-defined k outs)))))

(local (defthm fq468-projection-native-scale-emit-clock-is-not-a-flush
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-projection-native-emit-inputs lanes k envs outs)
             (not (fq468-projection-scale-flush (fq468-g50-projection-native-postscale-view) k outs))))
  :hints (("Goal" :use fq468-g50-native-emit-counts-ordered-issues-and-stops-on-the-last-retirement
           :in-theory (e/d (fq468-projection-emit-clock)
                           (fq468-outputs fq468-projection-native-emit-inputs fq468-projection-scale-flush
                            fq468-projection-emit-count fq468-projection-tile-pin fq468-projection-engine-phase
                            fq468-projection-scale-advance fq468-projection-scale-takes-result))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-native-scale-captured-state-has-exactly-four-slots
  (let ((slots (fq468-projection-scale-captured-stages view tiles k outs)))
    (equal (list (nth 0 slots) (nth 1 slots) (nth 2 slots) (nth 3 slots)) slots))
  :hints (("Goal" :in-theory (e/d (fq468-projection-scale-captured-stages nth)
                                   (fq468-projection-scale-valid fq468-projection-scale-tile-data
                                    fq468-projection-tile-pin logext))))
  :rule-classes nil))

(defthm fq468-g50-native-scale-clock-supplies-the-four-slot-physical-transition
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-projection-native-scale-inputs lanes k envs outs)
             (fq468-projection-scale-clock (fq468-g50-projection-native-postscale-view)
                                           (fq468-g50-projection-native-scale-tiles) k outs)))
  :hints (("Goal"
           :use (fq468-projection-native-scale-emit-clock-is-not-a-flush
                 fq468-g50-native-scale-advance-captures-the-physical-issued-row
                 fq468-projection-native-scale-advance-splits-the-selected-dot-and-metadata
                 (:instance fq468-g50-native-scale-advances-the-exact-signed-products
                            (tiles (fq468-g50-projection-native-scale-tiles)))
                 (:instance fq468-g50-native-scale-advances-the-exact-registered-sum
                            (tiles (fq468-g50-projection-native-scale-tiles)))
                 fq468-g50-native-scale-stall-retains-the-issued-row-and-its-tile-operands
                 (:instance fq468-g50-native-scale-stall-holds-the-operands-slot
                            (tiles (fq468-g50-projection-native-scale-tiles)))
                 (:instance fq468-g50-native-scale-stall-holds-the-products-slot
                            (tiles (fq468-g50-projection-native-scale-tiles)))
                 (:instance fq468-g50-native-scale-stall-holds-the-result-slot
                            (tiles (fq468-g50-projection-native-scale-tiles)))
                 (:instance fq468-projection-native-scale-captured-state-has-exactly-four-slots
                            (view (fq468-g50-projection-native-postscale-view)) (tiles (fq468-g50-projection-native-scale-tiles))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-native-scale-captured-state-has-exactly-four-slots
                            (view (fq468-g50-projection-native-postscale-view)) (tiles (fq468-g50-projection-native-scale-tiles))
                            (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-native-scale-inputs fq468-projection-scale-clock)
                           (fq468-outputs fq468-projection-native-emit-inputs fq468-projection-native-scale-selection-defined
                            fq468-projection-native-scale-operands-defined fq468-projection-native-scale-products-defined
                            fq468-projection-native-scale-result-defined fq468-projection-scale-advance fq468-projection-scale-flush
                            fq468-projection-scale-valid fq468-projection-scale-captured-stages fq468-projection-scale-issued-data
                            fq468-projection-scale-products fq468-projection-scale-add-products fq468-projection-scale-split-operands
                            fq468-projection-tile-pin nth))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-native-scale-window (n k lanes envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-scale-window (1- n) k lanes envs outs)
         (fq468-projection-native-scale-inputs lanes (+ k (* 2 (1- n))) envs outs))))

(defthm fq468-g50-native-scale-window-supplies-the-ordered-physical-pipeline
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-projection-native-scale-window n k lanes envs outs)
             (and (fq468-projection-scale-window n k (fq468-g50-projection-native-postscale-view)
                                                   (fq468-g50-projection-native-scale-tiles) outs)
                  (fq468-projection-native-emit-window n k lanes envs outs))))
  :hints (("Goal" :induct (fq468-projection-native-scale-window n k lanes envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-projection-native-scale-inputs)
                           (fq468-outputs fq468-projection-scale-clock fq468-projection-native-emit-inputs
                            fq468-projection-native-scale-selection-defined fq468-projection-native-scale-operands-defined
                            fq468-projection-native-scale-products-defined fq468-projection-native-scale-result-defined
                            fq468-projection-scale-valid)))
          ("Subgoal *1/2" :use ((:instance fq468-g50-native-scale-clock-supplies-the-four-slot-physical-transition
                                          (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(defthm fq468-g50-native-scale-done-has-published-all-ranked-rows
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (tiles (fq468-g50-projection-native-scale-tiles))
         (observed (fq468-projection-scale-observed-results n k view outs)))
    (implies (and (natp k) (posp n) (posp lanes) (<= lanes 64)
                  (equal (fq468-projection-emit-count view k outs) 0)
                  (equal (fq468-projection-scale-captured-stages view tiles k outs) '(nil nil nil nil))
                  (fq468-projection-native-scale-window n k lanes envs outs)
                  (fq468-projection-native-emit-output-window n k lanes envs outs)
                  (equal (fq468-projection-engine-phase view (+ k (* 2 n)) outs) 5))
             (and (equal (fq468-projection-emit-observed-rows observed) (fq468-projection-emit-row-prefix lanes))
                  (not (fq468-projection-scale-pending (fq468-projection-scale-history n k view tiles outs))))))
  :hints (("Goal"
           :use (fq468-g50-native-scale-window-supplies-the-ordered-physical-pipeline
                 fq468-g50-native-emit-clocks-supply-the-ordered-retirement-window
                 fq468-g50-native-emit-output-clocks-supply-the-physical-retirement-window
                 (:instance fq468-projection-done-retires-all-expected-rows
                            (engine (fq468-g50-projection-native-postscale-view))
                            (tiles (fq468-g50-projection-native-scale-tiles)) (outs (fq468-outputs envs initst))))
           :in-theory (disable fq468-outputs fq468-projection-native-scale-window fq468-projection-native-emit-output-window
                               fq468-projection-scale-window fq468-projection-emit-window fq468-projection-native-emit-window
                               fq468-projection-scale-retirement-window fq468-projection-scale-observed-results
                               fq468-projection-scale-history fq468-projection-emit-observed-rows fq468-projection-emit-row-prefix)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-scale-done-publishes-the-complete-modeled-group
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (tiles (fq468-g50-projection-native-scale-tiles)))
    (implies (and (natp k) (posp n) (posp lanes) (<= lanes 64)
                  (equal (fq468-projection-emit-count view k outs) 0)
                  (equal (fq468-projection-scale-captured-stages view tiles k outs) '(nil nil nil nil))
                  (fq468-projection-native-scale-window n k lanes envs outs)
                  (fq468-projection-native-emit-output-window n k lanes envs outs)
                  (fq468-projection-scale-model-window n k view tiles xs stripes meta input-exp outs)
                  (equal (len xs) 256) (fq468-projection-a16-list-p xs)
                  (equal (fq468-projection-engine-phase view (+ k (* 2 n)) outs) 5))
             (equal (fq468-projection-scale-observed-results n k view outs)
                    (fq468-projection-model-row-records (fq468-projection-emit-row-prefix lanes)
                                                       xs stripes meta input-exp))))
  :hints (("Goal"
           :use (fq468-g50-native-scale-done-has-published-all-ranked-rows
                 fq468-g50-native-scale-window-supplies-the-ordered-physical-pipeline
                 fq468-g50-native-emit-output-clocks-supply-the-physical-retirement-window
                 (:instance fq468-projection-accepted-results-are-the-model-records-for-their-rows
                            (engine (fq468-g50-projection-native-postscale-view))
                            (tiles (fq468-g50-projection-native-scale-tiles)) (outs (fq468-outputs envs initst))))
           :in-theory (disable fq468-outputs fq468-projection-native-scale-window fq468-projection-native-emit-output-window
                               fq468-projection-scale-window fq468-projection-emit-window fq468-projection-native-emit-window
                               fq468-projection-scale-retirement-window fq468-projection-scale-observed-results
                               fq468-projection-scale-model-window fq468-projection-emit-observed-rows
                               fq468-projection-emit-row-prefix fq468-projection-model-row-records fq468-projection-a16-list-p)
           :do-not-induct t))
  :rule-classes nil)
