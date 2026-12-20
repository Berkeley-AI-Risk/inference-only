(in-package "SV")

(include-book "projection-native-scale-select" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-postscale-and-tile-hold-use-the-same-clock-samples
  (let ((scale (fq468-projection-postscale-ports-fsm-constraints)))
    (and (equal scale (fq468-g50-postscale-tile-0-retention-ports-fsm-constraints))
         (equal scale (fq468-g50-postscale-tile-1-retention-ports-fsm-constraints))
         (equal scale (fq468-g50-postscale-tile-2-retention-ports-fsm-constraints))
         (equal scale (fq468-g50-postscale-tile-3-retention-ports-fsm-constraints))))
  :hints (("Goal" :in-theory (enable fq468-projection-postscale-ports-fsm-constraints
                                    fq468-g50-postscale-tile-0-retention-ports-fsm-constraints
                                    fq468-g50-postscale-tile-1-retention-ports-fsm-constraints
                                    fq468-g50-postscale-tile-2-retention-ports-fsm-constraints
                                    fq468-g50-postscale-tile-3-retention-ports-fsm-constraints)))
  :rule-classes nil))

(local (defthm fq468-projection-native-scale-stall-closes-the-tile-read-gate
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (ports (fq468-projection-tile-issue-edge-fsm-output-map)))
    (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                  (not (fq468-projection-scale-advance view k outs)))
             (equal (fq468-projection-tile-pin 'issue-seen ports k outs) 0)))
  :hints (("Goal" :use fq468-g50-native-emit-counts-ordered-issues-and-stops-on-the-last-retirement
           :in-theory (e/d (fq468-projection-emit-clock fq468-projection-tile-pin
                            fq468-g50-projection-native-postscale-view fq468-projection-tile-issue-edge-fsm-output-map
                            fq468-projection-postscale-ports-fsm-output-map)
                           (fq468-projection-native-emit-inputs fq468-projection-scale-advance
                            fq468-outputs lhs-eval-zx nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-native-scale-stall-satisfies-the-selected-tile-hold-clock
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view)))
    (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                  (not (fq468-projection-scale-advance view k outs))
                  (unsigned-byte-p 2 tile))
             (fq468-g50-projection-postscale-no-issue-clock tile k envs outs)))
  :hints (("Goal"
           :use (fq468-projection-postscale-and-tile-hold-use-the-same-clock-samples
                 fq468-projection-native-scale-stall-closes-the-tile-read-gate)
           :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                            fq468-g50-projection-postscale-no-issue-clock unsigned-byte-p integer-range-p)
                           (fq468-clock fq468-outputs fq468-projection-tile-pin
                            fq468-projection-scale-advance fq468-projection-scale-valid fq468-projection-emit-count))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-native-scale-tile-slot-reads-the-selected-operands
  (let ((tiles (fq468-g50-projection-native-scale-tiles)))
    (implies (unsigned-byte-p 2 tile)
             (equal (fq468-projection-scale-tile-data row (nth tile tiles) k outs)
                    (let ((values (fq468-g50-projection-selected-postscale-operands tile k outs)))
                      (list row (logext 35 (car values)) (caddr values) (logext 8 (cadr values)))))))
  :hints (("Goal" :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :in-theory (e/d (fq468-projection-scale-tile-data fq468-g50-projection-native-scale-tiles
                            fq468-g50-projection-native-scale-tile-view fq468-g50-projection-selected-postscale-operands
                            fq468-projection-tile-pin unsigned-byte-p integer-range-p)
                           (lhs-eval-zx logext))))
  :rule-classes nil))

(local (defthm fq468-projection-native-scale-stall-retains-the-selected-row-tag
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view)))
    (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                  (not (fq468-projection-scale-advance view k outs))
                  (fq468-projection-native-scale-selection-defined k outs))
             (and (equal (fq468-projection-tile-pin 'row-0 view (+ 2 k) outs)
                         (fq468-projection-tile-pin 'row-0 view k outs))
                  (equal (fq468-projection-tile-pin 'selected-tile view (+ 2 k) outs)
                         (fq468-projection-tile-pin 'selected-tile view k outs)))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-advance-and-offer-follow-the-retirement-slot
                 (:instance fq468-g50-postscale-stall-retains-the-selected-tile-and-issued-row
                            (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                            fq468-projection-native-scale-selection-defined fq468-projection-scale-advance
                            fq468-g50-projection-native-postscale-view fq468-projection-tile-pin fq468-clock fq468-outputs
                            fq468-projection-postscale-ports-fsm-output-map unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            fq468-projection-postscale-operands-defined-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-native-scale-stall-retains-the-issued-row-and-its-tile-operands
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (tiles (fq468-g50-projection-native-scale-tiles)))
    (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                  (not (fq468-projection-scale-advance view k outs))
                  (implies (fq468-projection-scale-valid 0 view k outs)
                           (fq468-projection-native-scale-selection-defined k outs)))
             (equal (nth 0 (fq468-projection-scale-captured-stages view tiles (+ 2 k) outs))
                    (nth 0 (fq468-projection-scale-captured-stages view tiles k outs)))))
  :hints (("Goal"
           :use (fq468-projection-native-scale-stall-retains-the-selected-row-tag
                 fq468-g50-native-emit-validity-follows-each-issued-or-held-slot
                 (:instance fq468-projection-native-scale-stall-satisfies-the-selected-tile-hold-clock
                            (tile (fq468-projection-tile-pin 'selected-tile (fq468-g50-projection-native-postscale-view)
                                                             k (fq468-outputs envs initst))))
                 (:instance fq468-g50-projection-no-issue-preserves-the-selected-postscale-operands
                            (tile (fq468-projection-tile-pin 'selected-tile (fq468-g50-projection-native-postscale-view)
                                                             k (fq468-outputs envs initst))))
                 (:instance fq468-projection-native-scale-tile-slot-reads-the-selected-operands
                            (tile (fq468-projection-tile-pin 'selected-tile (fq468-g50-projection-native-postscale-view)
                                                             k (fq468-outputs envs initst)))
                            (row (fq468-projection-tile-pin 'row-0 (fq468-g50-projection-native-postscale-view)
                                                            k (fq468-outputs envs initst)))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-native-scale-tile-slot-reads-the-selected-operands
                            (k (+ 2 k))
                            (tile (fq468-projection-tile-pin 'selected-tile (fq468-g50-projection-native-postscale-view)
                                                             k (fq468-outputs envs initst)))
                            (row (fq468-projection-tile-pin 'row-0 (fq468-g50-projection-native-postscale-view)
                                                            k (fq468-outputs envs initst)))
                            (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-native-scale-selection-defined fq468-projection-scale-captured-stages)
                           (fq468-projection-native-emit-inputs fq468-projection-scale-advance fq468-projection-scale-valid
                            fq468-g50-projection-postscale-no-issue-clock fq468-g50-projection-selected-postscale-operands
                            fq468-projection-postscale-operands-defined-p fq468-projection-scale-tile-data
                            fq468-projection-tile-pin fq468-outputs nth logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
