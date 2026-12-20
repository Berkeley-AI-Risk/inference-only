(in-package "SV")

(include-book "projection-native-column-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-tile-done" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-native-engine-release (k envs outs)
  (let ((map (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (and (fq468-clock (fq468-projection-engine-calendar-ports-fsm-constraints) k envs outs)
         (equal (fq468-projection-tile-pin 'reset-seen map k outs) 1)
         (equal (fq468-projection-tile-pin 'reset-rise-seen map (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'reset-after-seen map (+ 2 k) outs) 1))))

(defund fq468-projection-native-engine-drain-inputs (k envs outs)
  (let ((map (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (and (fq468-projection-native-engine-release k envs outs)
         (equal (fq468-projection-tile-pin 'clear-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'error-seen map k outs) 0)
         (unsigned-byte-p 4 (fq468-projection-tile-pin 'done-seen map k outs)))))

(defthm fq468-g50-physical-engine-leaves-drain-exactly-on-four-done-pins
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-engine-view)))
    (implies (and (fq468-projection-native-engine-drain-inputs k envs outs)
                  (equal (fq468-projection-engine-phase engine k outs) 3))
             (equal (fq468-projection-engine-phase engine (+ 2 k) outs)
                    (if (equal (fq468-projection-tile-pin 'tile-done-vector engine k outs) 15) 4 3))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-engine-drain-waits-for-all-tile-done-pins
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-engine-drain-inputs fq468-projection-native-engine-release
                            fq468-g50-projection-native-engine-view fq468-projection-engine-phase
                            fq468-projection-tile-pin fq468-clock fq468-outputs
                            fq468-projection-engine-calendar-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-native-engine-gate-inputs (k envs outs)
  (let ((map (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (and (fq468-projection-native-engine-release k envs outs)
         (unsigned-byte-p 3 (fq468-projection-tile-pin 'phase-seen map k outs))
         (unsigned-byte-p 4 (fq468-projection-tile-pin 'pause-seen map k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'valid-seen map k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'live-seen map k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'advance-seen map k outs))
         (unsigned-byte-p 7 (fq468-projection-tile-pin 'lanes-seen map k outs))
         (unsigned-byte-p 7 (fq468-projection-tile-pin 'issue-count-seen map k outs)))))

(defund fq468-projection-native-engine-admission (map k outs)
  (if (and (equal (fq468-projection-tile-pin 'phase-seen map k outs) 2)
           (equal (fq468-projection-tile-pin 'pause-seen map k outs) 0)
           (equal (fq468-projection-tile-pin 'live-seen map k outs) 1)
           (equal (fq468-projection-tile-pin 'valid-seen map k outs) 1))
      1 0))

(defund fq468-projection-native-engine-read (map k outs)
  (if (and (equal (fq468-projection-tile-pin 'phase-seen map k outs) 4)
           (< (fq468-projection-tile-pin 'issue-count-seen map k outs)
              (fq468-projection-tile-pin 'lanes-seen map k outs))
           (equal (fq468-projection-tile-pin 'advance-seen map k outs) 1)
           (equal (fq468-projection-tile-pin 'live-seen map k outs) 1))
      1 0))

(defthm fq468-g50-physical-engine-shares-the-admission-and-result-read-gates
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-engine-calendar-ports-fsm-output-map))
         (admission (fq468-projection-native-engine-admission map k outs))
         (read (fq468-projection-native-engine-read map k outs)))
    (implies (fq468-projection-native-engine-gate-inputs k envs outs)
             (and (equal (fq468-projection-tile-pin 'fire-seen map k outs) admission)
                  (equal (fq468-projection-tile-pin 'accept-0 map k outs) admission)
                  (equal (fq468-projection-tile-pin 'accept-1 map k outs) admission)
                  (equal (fq468-projection-tile-pin 'accept-2 map k outs) admission)
                  (equal (fq468-projection-tile-pin 'accept-3 map k outs) admission)
                  (equal (fq468-projection-tile-pin 'read-0 map k outs) read)
                  (equal (fq468-projection-tile-pin 'read-1 map k outs) read)
                  (equal (fq468-projection-tile-pin 'read-2 map k outs) read)
                  (equal (fq468-projection-tile-pin 'read-3 map k outs) read))))
  :hints (("Goal" :use ((:instance fq468-g50-projection-engine-gates-all-tile-admissions-and-reads (base-cycle k)))
           :in-theory (e/d (fq468-projection-native-engine-gate-inputs fq468-projection-native-engine-release
                            fq468-projection-native-engine-admission fq468-projection-native-engine-read
                            fq468-projection-tile-pin fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-native-engine-pause-inputs (k envs outs)
  (let ((map (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (and (fq468-projection-native-engine-gate-inputs k envs outs)
         (equal (fq468-projection-tile-pin 'kill-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'start-seen map k outs) 0)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'desc-ok-seen map k outs)))))

(defthm fq468-g50-physical-engine-pause-counts-the-clocks-between-admissions
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-engine-view))
         (pause (fq468-projection-engine-pause engine k outs))
         (fire (fq468-projection-tile-pin 'weight-fire engine k outs)))
    (implies (fq468-projection-native-engine-pause-inputs k envs outs)
             (and (unsigned-byte-p 4 pause) (unsigned-byte-p 1 fire)
                  (implies (equal fire 1) (equal pause 0))
                  (equal (fq468-projection-engine-pause engine (+ 2 k) outs)
                         (cond ((equal fire 1) 15) ((equal pause 0) 0) (t (1- pause)))))))
  :hints (("Goal"
           :use (fq468-g50-physical-engine-shares-the-admission-and-result-read-gates
                 (:instance fq468-g50-projection-engine-advances-the-physical-pause
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-engine-pause-inputs fq468-projection-native-engine-gate-inputs
                            fq468-projection-native-engine-release fq468-projection-native-engine-admission
                            fq468-g50-projection-native-engine-view fq468-projection-engine-pause
                            fq468-projection-tile-pin fq468-clock fq468-outputs
                            fq468-projection-engine-calendar-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)
