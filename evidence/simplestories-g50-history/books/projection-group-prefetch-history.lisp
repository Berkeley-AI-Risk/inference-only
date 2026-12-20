(in-package "SV")

(include-book "projection-head-prefetch-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-group-prefetch-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-weight-ownership-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-group-prefetch-clock (k envs outs)
  (let* ((group (fq468-head-group-activation-clock-fsm-output-map))
         (phase (fq468-frame-buffer-pin group 'phase-seen k outs))
         (groups (fq468-frame-buffer-pin group 'groups-seen k outs)))
    (and (fq468-clock (fq468-head-group-activation-clock-fsm-constraints) k envs outs)
         (fq468-clock (fq468-memory-edge-fsm-constraints) k envs outs)
         (fq468-clock (fq468-projection-load-ram-fsm-constraints) k envs outs)
         (equal (fq468-frame-buffer-pin group 'low-seen k outs) 1)
         (equal (fq468-frame-buffer-pin group 'rise-seen (+ 1 k) outs) 1)
         (equal (fq468-frame-buffer-pin group 'after-seen (+ 2 k) outs) 1)
         (equal (fq468-frame-buffer-pin group 'lock-seen k outs) 1)
         (equal (fq468-frame-buffer-pin group 'clear-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 'up-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 'fail-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 'sf-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 'ef-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 'start-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 'act-valid-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 'we-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 're-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 'ge-seen k outs) 0)
         (equal (fq468-frame-buffer-pin group 'cols-seen k outs) 256)
         (case phase
           (2 (and (equal (fq468-frame-buffer-pin group 'col-seen k outs) 0)
                   (fq468-projection-weight-owner-at k outs)
                   (equal (fq468-frame-buffer-pin group 'sd-seen k outs) 0)
                   (equal (fq468-frame-buffer-pin group 'ed-seen k outs) 0)
                   (unsigned-byte-p 1 (fq468-frame-buffer-pin group 'ss-seen k outs))))
           (3 (and (unsigned-byte-p 8 (fq468-frame-buffer-pin group 'col-seen k outs))
                   (unsigned-byte-p 1 (fq468-frame-buffer-pin group 'take-seen k outs))
                   (unsigned-byte-p 7 groups)
                   (unsigned-byte-p 6 (fq468-frame-buffer-pin group 'group-seen k outs))
                   (< (fq468-frame-buffer-pin group 'group-seen k outs) groups)))
           (otherwise nil)))))

(local (defthm fq468-group-prefetch-and-reader-observe-the-same-phase
  (and (equal (fq468-head-group-activation-clock-fsm-constraints)
              (fq468-projection-weight-owner-fsm-constraints))
       (equal (fq468-frame-buffer-pin (fq468-head-group-activation-clock-fsm-output-map) 'phase-seen k outs)
              (fq468-projection-weight-owner-pin 'pp-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-weight-owner-pin fq468-frame-buffer-pin
                            (:e fq468-head-group-activation-clock-fsm-constraints)
                            (:e fq468-projection-weight-owner-fsm-constraints))
                           (lhs-eval-zx nth))))
  :rule-classes nil))

(local (defthm fq468-g50-group-start-prefetch-clock-has-no-weight-transfer
  (let* ((outs (fq468-outputs envs initst))
         (group (fq468-head-group-activation-clock-fsm-output-map)))
    (implies (and (fq468-g50-group-prefetch-clock k envs outs)
                  (equal (fq468-frame-buffer-pin group 'phase-seen k outs) 2))
             (equal (fq468-frame-buffer-pin group 'take-seen k outs) 0)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-quiescent-reader-cannot-transfer-weight (base-cycle k))
                 (:instance fq468-group-prefetch-and-reader-observe-the-same-phase
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-g50-group-prefetch-clock fq468-projection-weight-owner-at
                            fq468-projection-weight-ownership fq468-projection-weight-owner-pin
                            fq468-frame-buffer-pin fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-group-prefetch-clock-establishes-the-physical-schedule
  (let ((map (fq468-projection-activation-ports-fsm-output-map))
        (outs (fq468-outputs envs initst)))
    (implies (fq468-g50-group-prefetch-clock k envs outs)
             (and (equal (fq468-frame-buffer-pin map 'write-seen k outs) 0)
                  (fq468-projection-activation-schedule-clock map k t outs)
                  (unsigned-byte-p 8 (fq468-frame-buffer-pin map 'column (+ 2 k) outs)))))
  :hints (("Goal"
           :use (fq468-g50-group-start-prefetch-clock-has-no-weight-transfer
                 (:instance fq468-g50-head-group-start-keeps-the-primed-activation-column
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-group-weight-transfer-prefetches-the-next-physical-column
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-g50-group-prefetch-clock
                            fq468-projection-activation-schedule-clock fq468-projection-activation-final-beat
                            fq468-frame-buffer-pin unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            fq468-projection-weight-owner-at
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-group-frame-supplies-any-resident-column
   (implies (and (natp n) (natp column) (< column n)
                 (fq468-g50-head-frame-in-projection-ram n k values outs))
            (equal (fq468-projection-activation-cell column
                            (fq468-projection-activation-ports-fsm-output-map) k outs)
                   (loghead 16 (nth column values))))
   :hints (("Goal" :induct (fq468-g50-head-frame-in-projection-ram n k values outs)
            :in-theory (disable fq468-projection-activation-cell loghead nth)))
   :rule-classes nil))

(local
 (defthm fq468-group-no-activation-write-keeps-a-defined-prefix-of-the-frame
   (let ((map (fq468-projection-activation-ports-fsm-output-map))
         (outs (fq468-outputs envs initst)))
     (implies (and (natp n) (<= n 256)
                   (fq468-g50-head-frame-in-projection-ram n k values outs)
                   (fq468-clock (fq468-projection-load-ram-fsm-constraints) k envs outs)
                   (equal (fq468-frame-buffer-pin map 'write-seen k outs) 0))
              (fq468-g50-head-frame-in-projection-ram n (+ 2 k) values outs)))
   :hints (("Goal"
            :induct (fq468-g50-head-frame-in-projection-ram n k values (fq468-outputs envs initst))
            :in-theory (disable fq468-outputs fsm-eval g50-candidate-board-fsm fq468-frame-buffer-pin
                                fq468-clock fq468-projection-activation-cell loghead nth))
           ("Subgoal *1/2" :use ((:instance fq468-g50-activation-store-holds-an-unselected-column
                                             (column (1- n))))))
   :rule-classes nil))

(defthm fq468-g50-group-prefetch-preserves-the-frame-and-prepares-the-next-admission
  (let* ((map (fq468-projection-activation-ports-fsm-output-map))
         (outs (fq468-outputs envs initst))
         (next (+ 2 k)))
    (implies (and (fq468-g50-group-prefetch-clock k envs outs)
                  (fq468-g50-head-frame-in-projection-ram 256 k values outs)
                  (fq468-g50-head-latch-has-its-column k values outs))
             (and (fq468-g50-head-frame-in-projection-ram 256 next values outs)
                  (implies (not (fq468-projection-activation-final-beat map k outs))
                           (fq468-g50-head-latch-has-its-column next values outs)))))
  :hints (("Goal"
           :use (fq468-g50-group-prefetch-clock-establishes-the-physical-schedule
                 fq468-g50-activation-ram-provides-the-read-clock
                 (:instance fq468-group-no-activation-write-keeps-a-defined-prefix-of-the-frame (n 256))
                 (:instance fq468-group-frame-supplies-any-resident-column
                            (n 256)
                            (column (fq468-frame-buffer-pin (fq468-projection-activation-ports-fsm-output-map)
                                                           'read-row-seen k (fq468-outputs envs initst)))
                            (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-g50-group-prefetch-clock fq468-g50-head-latch-has-its-column
                            fq468-projection-activation-schedule-clock fq468-projection-activation-reader-clock
                            fq468-frame-buffer-transfers unsigned-byte-p integer-range-p)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fq468-clock
                            fq468-frame-buffer-pin fq468-g50-head-frame-in-projection-ram
                            fq468-projection-activation-cell fq468-projection-activation-final-beat loghead nth))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-g50-group-prefetch-window (n k envs outs)
  (if (zp n)
      t
    (let ((map (fq468-projection-activation-ports-fsm-output-map)))
      (and (fq468-g50-group-prefetch-clock k envs outs)
           (if (fq468-projection-activation-final-beat map k outs)
               (equal n 1)
             (fq468-g50-group-prefetch-window (1- n) (+ 2 k) envs outs))))))

(local
 (defun fq468-group-prefetch-admissions-induct (n k age)
   (if (zp n)
       (list k age)
     (fq468-group-prefetch-admissions-induct (1- n) (+ 2 k) (+ 1 age)))))

(local
 (defthm fq468-group-activation-admissions-on-one-clock
   (equal (fq468-projection-activation-admissions 1 map k age outs)
          (if (equal (fq468-frame-buffer-pin map 'weight-take k outs) 1)
              (list (list age (fq468-frame-buffer-pin map 'column k outs)))
            nil))
   :hints (("Goal"
            :expand ((fq468-projection-activation-admissions 1 map k age outs)
                     (fq468-projection-activation-admissions 0 map (+ 2 k) (+ 1 age) outs))
            :in-theory (disable fq468-frame-buffer-pin)
            :do-not-induct t))))

(local
 (defthm fq468-one-group-admission-uses-the-current-latched-word
   (let ((map (fq468-projection-activation-ports-fsm-output-map)))
     (implies (and (equal k (fq468-after-clocks age epoch))
                   (fq468-g50-head-latch-has-its-column k values outs))
              (fq468-projection-admissions-use-model-words
               (fq468-projection-activation-admissions 1 map k age outs) epoch map values outs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-g50-head-latch-has-its-column
                             fq468-projection-admissions-use-model-words)
                            (fq468-after-clocks fq468-frame-buffer-pin loghead nth
                             (:e fq468-projection-activation-ports-fsm-output-map) unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-group-prefetch-window-supplies-every-admitted-activation
  (let ((map (fq468-projection-activation-ports-fsm-output-map))
        (outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp age) (natp epoch)
                  (equal k (fq468-after-clocks age epoch))
                  (fq468-g50-group-prefetch-window n k envs outs)
                  (fq468-g50-head-frame-in-projection-ram 256 k values outs)
                  (fq468-g50-head-latch-has-its-column k values outs))
             (fq468-projection-admissions-use-model-words
              (fq468-projection-activation-admissions n map k age outs) epoch map values outs)))
  :hints (("Goal"
           :induct (fq468-group-prefetch-admissions-induct n k age)
           :in-theory (e/d (fq468-g50-head-latch-has-its-column fq468-g50-group-prefetch-window
                            fq468-projection-activation-admissions fq468-projection-admissions-use-model-words)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fq468-frame-buffer-pin
                            fq468-g50-group-prefetch-clock fq468-g50-head-frame-in-projection-ram
                            fq468-projection-activation-final-beat fq468-after-clocks loghead nth
                            (:e fq468-projection-activation-ports-fsm-output-map) unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-group-prefetch-preserves-the-frame-and-prepares-the-next-admission
                 (:instance fq468-one-group-admission-uses-the-current-latched-word
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-frame-buffer-sample-offset-is-linear (n age) (k epoch))
                 (:instance fq468-frame-buffer-sample-offset-is-linear (n (+ 1 age)) (k epoch)))
           :expand ((fq468-projection-activation-admissions 1
                      (fq468-projection-activation-ports-fsm-output-map) k age (fq468-outputs envs initst)))))
  :rule-classes nil)
