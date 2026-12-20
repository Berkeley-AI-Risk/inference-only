(in-package "SV")

(include-book "embedding-tied-header-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-tied-header-control-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-tied-header-control-fsm-output-map))) (nth k outs)))

(defund fq468-tied-group-lanes (group)
  (if (equal group 62) 51 64))

(defund fq468-tied-header-reader-state (group k outs)
  (and (unsigned-byte-p 6 group) (< group 63)
       (equal (fq468-tied-header-control-pin 'phase-seen k outs) 2)
       (equal (fq468-tied-header-control-pin 'owner-seen k outs) 1)
       (equal (fq468-tied-header-control-pin 'layer-seen k outs) 7)
       (equal (fq468-tied-header-control-pin 'job-seen k outs) 7)
       (equal (fq468-tied-header-control-pin 'group-seen k outs) group)
       (equal (fq468-tied-header-control-pin 'lanes-seen k outs) (fq468-tied-group-lanes group))
       (natp (fq468-tied-header-control-pin 'count-seen k outs))
       (<= (fq468-tied-header-control-pin 'count-seen k outs) (fq468-tied-group-lanes group))))

(defund fq468-tied-header-live-control-sample (k outs)
  (and (equal (fq468-tied-header-control-pin 'clear-seen k outs) 0)
       (equal (fq468-tied-header-control-pin 'fail-seen k outs) 0)
       (equal (fq468-tied-header-control-pin 'meta-fail-seen k outs) 0)
       (equal (fq468-tied-header-control-pin 'upstream-seen k outs) 0)))

(defund fq468-tied-header-reader-clock (k envs outs)
  (let ((count (fq468-tied-header-control-pin 'count-seen k outs))
        (lanes (fq468-tied-header-control-pin 'lanes-seen k outs))
        (group (fq468-tied-header-control-pin 'group-seen k outs))
        (row-valid (fq468-tied-header-control-pin 'row-valid-seen k outs))
        (done-valid (fq468-tied-header-control-pin 'done-valid-seen k outs))
        (row (fq468-tied-header-control-pin 'row-seen k outs))
        (last (fq468-tied-header-control-pin 'last-seen k outs))
        (multiplier (fq468-tied-header-control-pin 'multiplier-seen k outs)))
    (and (fq468-clock (fq468-tied-header-control-fsm-constraints) k envs outs)
         (fq468-tied-header-live-control-sample k outs)
         (equal (fq468-tied-header-control-pin 'reset-seen k outs) 1)
         (equal (fq468-tied-header-control-pin 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-tied-header-control-pin 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-tied-header-control-pin 'rise-clear-seen (+ 1 k) outs) 0)
         (unsigned-byte-p 1 row-valid) (unsigned-byte-p 1 done-valid)
         (unsigned-byte-p 13 row) (unsigned-byte-p 1 last) (unsigned-byte-p 16 multiplier)
         (equal (fq468-tied-header-control-pin 'rise-take-row-seen (+ 1 k) outs) row-valid)
         (equal (fq468-tied-header-control-pin 'rise-take-done-seen (+ 1 k) outs)
                (if (equal count lanes) done-valid 0))
         (implies (equal row-valid 1)
                  (and (< count lanes) (equal row (+ (* 64 group) count))
                       (equal last (if (equal (+ 1 count) lanes) 1 0))
                       (< 0 multiplier) (< multiplier 32768))))))

(defund fq468-tied-header-installed-state (group k outs)
  (and (unsigned-byte-p 6 group) (< group 63)
       (equal (fq468-tied-header-control-pin 'phase-seen k outs) 3)
       (equal (fq468-tied-header-control-pin 'owner-seen k outs) 0)
       (equal (fq468-tied-header-control-pin 'layer-seen k outs) 7)
       (equal (fq468-tied-header-control-pin 'job-seen k outs) 7)
       (equal (fq468-tied-header-control-pin 'group-seen k outs) group)
       (equal (fq468-tied-header-control-pin 'lanes-seen k outs) (fq468-tied-group-lanes group))
       (equal (fq468-tied-header-control-pin 'count-seen k outs) (fq468-tied-group-lanes group))))

(local (defthm fq468-tied-header-calendar-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defthm fq468-g50-tied-metadata-clock-advances-count-and-releases-the-complete-header
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-tied-header-control-pin 'count-seen k outs))
         (row (fq468-tied-header-control-pin 'row-valid-seen k outs))
         (done (and (equal count (fq468-tied-group-lanes group))
                    (equal (fq468-tied-header-control-pin 'done-valid-seen k outs) 1))))
    (implies (and (fq468-tied-header-reader-state group k outs)
                  (fq468-tied-header-reader-clock k envs outs))
             (and (equal (fq468-tied-header-control-pin 'take-row k outs) row)
                  (equal (fq468-tied-header-control-pin 'take-done k outs) (if done 1 0))
                  (equal (fq468-tied-header-control-pin 'count-seen (+ 2 k) outs) (+ count row))
                  (if done
                      (fq468-tied-header-installed-state group (+ 2 k) outs)
                    (fq468-tied-header-reader-state group (+ 2 k) outs)))))
  :hints (("Goal"
           :use (fq468-tied-header-calendar-indices
                 (:instance fq468-g50-tied-group-counts-accepted-metadata-and-opens-header-after-done
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-tied-header-reader-clock fq468-tied-header-reader-state
                            fq468-tied-header-live-control-sample fq468-tied-header-installed-state
                            fq468-tied-header-control-pin fq468-tied-header-control-fsm-output-map
                            fq468-tied-group-lanes fq468-outputs fq468-clock unsigned-byte-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-tied-header-reader-prefix (n k envs outs)
  (if (zp n)
      t
    (and (fq468-tied-header-reader-clock k envs outs)
         (equal (fq468-tied-header-control-pin 'done-valid-seen k outs) 0)
         (fq468-tied-header-reader-prefix (1- n) (+ 2 k) envs outs))))

(defun fq468-tied-header-offered-rows (n k outs)
  (if (zp n)
      0
    (+ (fq468-tied-header-control-pin 'row-valid-seen k outs)
       (fq468-tied-header-offered-rows (1- n) (+ 2 k) outs))))

(local (defthm fq468-tied-header-row-offer-is-a-bit
  (implies (fq468-tied-header-reader-clock k envs outs)
           (natp (fq468-tied-header-control-pin 'row-valid-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-tied-header-reader-clock unsigned-byte-p)))
  :rule-classes nil))

(local (defthm fq468-tied-header-reader-state-has-a-natural-count
  (implies (fq468-tied-header-reader-state group k outs)
           (natp (fq468-tied-header-control-pin 'count-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-tied-header-reader-state)))
  :rule-classes nil))

(local (defthm fq468-tied-header-reader-state-matches-the-lane-count
  (implies (fq468-tied-header-reader-state group k outs)
           (equal (fq468-tied-header-control-pin 'lanes-seen k outs)
                  (fq468-tied-group-lanes group)))
  :hints (("Goal" :in-theory (enable fq468-tied-header-reader-state)))
  :rule-classes nil))

(defthm fq468-g50-tied-metadata-prefix-preserves-the-descriptor-and-counts-all-rows
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k))
         (count (fq468-tied-header-control-pin 'count-seen k outs))
         (rows (fq468-tied-header-offered-rows n k outs)))
    (implies (and (fq468-tied-header-reader-prefix n k envs outs)
                  (fq468-tied-header-reader-state group k outs))
             (and (fq468-tied-header-reader-state group end outs)
                  (natp rows)
                  (equal (fq468-tied-header-control-pin 'count-seen end outs) (+ count rows)))))
  :hints (("Goal"
           :induct (fq468-tied-header-reader-prefix n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-tied-header-reader-prefix fq468-tied-header-offered-rows fq468-after-clocks)
                           (fq468-outputs fq468-tied-header-reader-clock fq468-tied-header-control-pin
                            fq468-tied-header-reader-state fq468-tied-header-installed-state fq468-tied-group-lanes))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-tied-metadata-clock-advances-count-and-releases-the-complete-header
                 (:instance fq468-tied-header-row-offer-is-a-bit (outs (fq468-outputs envs initst))))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use ((:instance fq468-tied-header-reader-state-has-a-natural-count
                            (outs (fq468-outputs envs initst))))))
  :rule-classes nil)

(local (defthm fq468-tied-header-calendar-first-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-tied-header-live-installed-state-offers-its-descriptor
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-tied-header-installed-state group k outs)
                  (fq468-tied-header-live-control-sample k outs)
                  (fq468-clock (fq468-tied-header-control-fsm-constraints) k envs outs))
             (and (equal (fq468-tied-header-control-pin 'header-valid k outs) 1)
                  (equal (fq468-tied-header-control-pin 'header-layer k outs) 7)
                  (equal (fq468-tied-header-control-pin 'header-job k outs) 7)
                  (equal (fq468-tied-header-control-pin 'header-group k outs) group)
                  (equal (fq468-tied-header-control-pin 'header-lanes k outs) (fq468-tied-group-lanes group)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-tied-group-header-exposes-the-installed-descriptor-while-live (base-cycle k))
                 (:instance fq468-tied-header-calendar-first-sample-has-no-overrides (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-tied-header-installed-state fq468-tied-header-live-control-sample
                            fq468-tied-header-control-pin fq468-tied-header-control-fsm-output-map
                            fq468-tied-group-lanes fq468-outputs fq468-clock unsigned-byte-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-tied-metadata-complete-prefix-and-done-offer-the-installed-header
  (let* ((outs (fq468-outputs envs initst))
         (done (fq468-after-clocks n k))
         (publish (+ 2 done)))
    (implies (and (fq468-tied-header-reader-state group k outs)
                  (fq468-tied-header-reader-prefix n k envs outs)
                  (equal (+ (fq468-tied-header-control-pin 'count-seen k outs)
                            (fq468-tied-header-offered-rows n k outs))
                         (fq468-tied-group-lanes group))
                  (fq468-tied-header-reader-clock done envs outs)
                  (equal (fq468-tied-header-control-pin 'done-valid-seen done outs) 1)
                  (fq468-tied-header-live-control-sample publish outs)
                  (fq468-clock (fq468-tied-header-control-fsm-constraints) publish envs outs))
             (and (equal (fq468-tied-header-control-pin 'take-done done outs) 1)
                  (equal (fq468-tied-header-control-pin 'take-row done outs) 0)
                  (equal (fq468-tied-header-control-pin 'header-valid publish outs) 1)
                  (equal (fq468-tied-header-control-pin 'header-layer publish outs) 7)
                  (equal (fq468-tied-header-control-pin 'header-job publish outs) 7)
                  (equal (fq468-tied-header-control-pin 'header-group publish outs) group)
                  (equal (fq468-tied-header-control-pin 'header-lanes publish outs) (fq468-tied-group-lanes group)))))
  :hints (("Goal"
           :use (fq468-g50-tied-metadata-prefix-preserves-the-descriptor-and-counts-all-rows
                 (:instance fq468-tied-header-reader-state-matches-the-lane-count
                   (k (fq468-after-clocks n k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-tied-metadata-clock-advances-count-and-releases-the-complete-header
                   (k (fq468-after-clocks n k)))
                 (:instance fq468-tied-header-live-installed-state-offers-its-descriptor
                   (k (+ 2 (fq468-after-clocks n k)))))
           :in-theory (e/d (fq468-tied-header-reader-clock)
                           (fq468-outputs fq468-after-clocks fq468-tied-header-reader-prefix fq468-tied-header-offered-rows
                            fq468-tied-header-reader-state fq468-tied-header-installed-state fq468-tied-header-control-pin
                            fq468-tied-header-live-control-sample fq468-tied-group-lanes fq468-clock
                            fq468-tied-header-control-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)
