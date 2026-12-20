(in-package "SV")

(include-book "projection-native-postscale-control" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-emit-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-native-emit-inputs (lanes k envs outs)
  (let* ((view (fq468-g50-projection-native-postscale-view))
         (count (fq468-projection-emit-count view k outs)))
    (and (fq468-projection-native-postscale-release k envs outs)
         (posp lanes) (<= lanes 64)
         (equal (fq468-projection-engine-phase view k outs) 4)
         (equal (fq468-projection-tile-pin 'live view k outs) 1)
         (equal (fq468-projection-tile-pin 'valid-lanes view k outs) lanes)
         (unsigned-byte-p 7 count) (<= count lanes)
         (unsigned-byte-p 4 (fq468-projection-tile-pin 'scale-valid view k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'result-ready view k outs))
         (implies (fq468-projection-scale-valid 3 view k outs)
                  (unsigned-byte-p 6 (fq468-projection-tile-pin 'row-3 view k outs))))))

(defthm fq468-g50-native-emit-advance-and-offer-follow-the-retirement-slot
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view)))
    (implies (fq468-projection-native-emit-inputs lanes k envs outs)
             (and (fq468-projection-scale-ready-clock view k outs)
                  (equal (fq468-projection-tile-pin 'result-valid view k outs)
                         (if (fq468-projection-scale-valid 3 view k outs) 1 0))
                  (unsigned-byte-p 1 (fq468-projection-tile-pin 'scale-advance view k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-postscale-offer-and-advance-are-independent-of-invalid-row-payload
                            (base-cycle k)))
           :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                            fq468-projection-scale-ready-clock fq468-projection-scale-advance fq468-projection-scale-valid
                            fq468-g50-projection-native-postscale-view fq468-projection-engine-phase
                            fq468-projection-tile-pin fq468-clock fq468-outputs fq468-projection-postscale-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take logbitp
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-native-emit-lanes-fit-the-physical-counter
  (implies (and (posp lanes) (<= lanes 64))
           (unsigned-byte-p 7 lanes))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(defthm fq468-g50-native-emit-counts-ordered-issues-and-stops-on-the-last-retirement
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view)))
    (implies (fq468-projection-native-emit-inputs lanes k envs outs)
             (and (fq468-projection-emit-clock lanes view k outs)
                  (natp (fq468-projection-emit-count view (+ 2 k) outs))
                  (<= (fq468-projection-emit-count view (+ 2 k) outs) lanes)
                  (equal (fq468-projection-tile-pin 'valid-lanes view (+ 2 k) outs) lanes))))
  :hints (("Goal"
           :use (fq468-native-emit-lanes-fit-the-physical-counter
                 fq468-g50-native-emit-advance-and-offer-follow-the-retirement-slot
                 (:instance fq468-g50-postscale-counts-issues-while-the-retirement-slot-is-invalid
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-postscale-emit-counts-issues-and-finishes-on-the-last-handshake
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                            fq468-projection-emit-clock fq468-projection-emit-count fq468-projection-engine-phase
                            fq468-projection-scale-valid fq468-projection-scale-ready-clock
                            fq468-projection-scale-advance fq468-projection-scale-takes-result fq468-projection-scale-flush
                            fq468-g50-projection-native-postscale-view fq468-projection-tile-pin
                            fq468-clock fq468-outputs fq468-projection-postscale-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take logbitp
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-native-emit-window (n k lanes envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-emit-window (1- n) k lanes envs outs)
         (fq468-projection-native-emit-inputs lanes (+ k (* 2 (1- n))) envs outs))))

(defthm fq468-g50-native-emit-clocks-supply-the-ordered-retirement-window
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view)))
    (implies (fq468-projection-native-emit-window n k lanes envs outs)
             (fq468-projection-emit-window n k lanes view outs)))
  :hints (("Goal" :induct (fq468-projection-native-emit-window n k lanes envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-emit-clock fq468-projection-native-emit-inputs))
          ("Subgoal *1/2" :use ((:instance fq468-g50-native-emit-counts-ordered-issues-and-stops-on-the-last-retirement
                                          (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)
