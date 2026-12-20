(in-package "SV")

(include-book "projection-native-wrapper-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-group-retirement-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-group-prefetch-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund fq468-group-retirement-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-projection-group-retirement-fsm-output-map) k outs))

(defund fq468-group-done-ready (k outs)
  (and (or (equal (fq468-group-retirement-pin 'saved-stream-seen k outs) 1)
           (equal (fq468-group-retirement-pin 'take-stream-seen k outs) 1))
       (or (equal (fq468-group-retirement-pin 'saved-engine-seen k outs) 1)
           (equal (fq468-group-retirement-pin 'take-engine-seen k outs) 1))))

(defund fq468-group-end-row (k outs)
  (min (fq468-group-retirement-pin 'rows-seen k outs)
       (* 64 (+ 1 (fq468-group-retirement-pin 'group-seen k outs)))))

(defund fq468-group-cursors-ready (k outs)
  (and (equal (fq468-group-retirement-pin 'row-seen k outs) (fq468-group-end-row k outs))
       (equal (fq468-group-retirement-pin 'column-seen k outs) 0)))

(defund fq468-group-runs-on-clock (k envs outs)
  (let ((group (fq468-group-retirement-pin 'group-seen k outs))
        (groups (fq468-group-retirement-pin 'groups-seen k outs))
        (row (fq468-group-retirement-pin 'row-seen k outs))
        (column (fq468-group-retirement-pin 'column-seen k outs))
        (columns (fq468-group-retirement-pin 'columns-seen k outs)))
    (and (fq468-clock (fq468-projection-group-retirement-fsm-constraints) k envs outs)
         (equal (fq468-group-retirement-pin 'reset-low-seen k outs) 1)
         (equal (fq468-group-retirement-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-group-retirement-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-group-retirement-pin 'phase-seen k outs) 3)
         (equal (fq468-group-retirement-pin 'clear-seen k outs) 0)
         (equal (fq468-group-retirement-pin 'locked-seen k outs) 1)
         (equal (fq468-group-retirement-pin 'upstream-seen k outs) 0)
         (equal (fq468-group-retirement-pin 'fail-seen k outs) 0)
         (equal (fq468-group-retirement-pin 'stream-fail-seen k outs) 0)
         (equal (fq468-group-retirement-pin 'engine-fail-seen k outs) 0)
         (equal (fq468-group-retirement-pin 'start-seen k outs) 0)
         (equal (fq468-group-retirement-pin 'activation-seen k outs) 0)
         (equal (fq468-group-retirement-pin 'activation-error-seen k outs) 0)
         (equal (fq468-group-retirement-pin 'weight-error-seen k outs) 0)
         (equal (fq468-group-retirement-pin 'result-error-seen k outs) 0)
         (unsigned-byte-p 6 group) (unsigned-byte-p 7 groups)
         (< group groups) (<= groups 64)
         (unsigned-byte-p 13 (fq468-group-retirement-pin 'rows-seen k outs))
         (unsigned-byte-p 13 row) (< row 8191)
         (unsigned-byte-p 10 column) (unsigned-byte-p 10 columns) (< column columns)
         (unsigned-byte-p 1 (fq468-group-retirement-pin 'saved-stream-seen k outs))
         (unsigned-byte-p 1 (fq468-group-retirement-pin 'saved-engine-seen k outs))
         (unsigned-byte-p 1 (fq468-group-retirement-pin 'take-stream-seen k outs))
         (unsigned-byte-p 1 (fq468-group-retirement-pin 'take-engine-seen k outs))
         (unsigned-byte-p 1 (fq468-group-retirement-pin 'take-weight-seen k outs))
         (unsigned-byte-p 1 (fq468-group-retirement-pin 'result-valid-seen k outs))
         (unsigned-byte-p 1 (fq468-group-retirement-pin 'result-ready-seen k outs)))))

(defthm fq468-g50-group-run-identifies-its-retirement-decision-and-cursor-check
  (let* ((outs (fq468-outputs envs initst))
         (complete (fq468-group-done-ready k outs)))
    (implies (fq468-group-runs-on-clock k envs outs)
             (and (equal (fq468-group-retirement-pin 'group-end k outs) (fq468-group-end-row k outs))
                  (equal (fq468-group-retirement-pin 'retiring-seen k outs) (if complete 1 0))
                  (equal (fq468-group-retirement-pin 'retire-error-seen k outs)
                         (if (and complete (not (fq468-group-cursors-ready k outs))) 1 0)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-group-retirement-requires-both-done-receipts-and-checks-the-cursors
                   (base-cycle k)))
           :in-theory (e/d (fq468-group-runs-on-clock fq468-group-done-ready fq468-group-end-row
                            fq468-group-cursors-ready fq468-group-retirement-pin fq468-projection-tile-pin
                            fq468-outputs fq468-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-g50-group-run-applies-the-checked-register-update
  (let* ((outs (fq468-outputs envs initst))
         (next (+ 2 k))
         (complete (fq468-group-done-ready k outs)))
    (implies (and (fq468-group-runs-on-clock k envs outs)
                  (implies complete (fq468-group-cursors-ready k outs)))
             (equal (list (fq468-group-retirement-pin 'phase-seen next outs)
                          (fq468-group-retirement-pin 'group-seen next outs)
                          (fq468-group-retirement-pin 'row-seen next outs)
                          (fq468-group-retirement-pin 'column-seen next outs)
                          (fq468-group-retirement-pin 'saved-stream-seen next outs)
                          (fq468-group-retirement-pin 'saved-engine-seen next outs))
                    (fq468-projection-group-run-next
                     (fq468-group-retirement-pin 'group-seen k outs)
                     (fq468-group-retirement-pin 'groups-seen k outs)
                     (fq468-group-retirement-pin 'row-seen k outs)
                     (fq468-group-retirement-pin 'column-seen k outs)
                     (fq468-group-retirement-pin 'columns-seen k outs)
                     (fq468-group-retirement-pin 'saved-stream-seen k outs)
                     (fq468-group-retirement-pin 'saved-engine-seen k outs)
                     (fq468-group-retirement-pin 'take-stream-seen k outs)
                     (fq468-group-retirement-pin 'take-engine-seen k outs)
                     (fq468-group-retirement-pin 'take-weight-seen k outs)
                     (fq468-group-retirement-pin 'result-valid-seen k outs)
                     (fq468-group-retirement-pin 'result-ready-seen k outs)
                     (if complete 1 0)))))
  :hints (("Goal"
           :use (fq468-g50-group-run-identifies-its-retirement-decision-and-cursor-check
                 (:instance fq468-g50-clean-projection-group-run-advances-or-finishes-exactly-on-retirement
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-group-runs-on-clock fq468-group-retirement-pin
                            fq468-projection-tile-pin fq468-outputs fq468-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p fq468-group-cursors-ready fq468-group-end-row
                            fq468-group-done-ready fq468-projection-group-run-next))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-group-result-and-wrapper-observe-the-same-handshake
  (equal (fq468-projection-wrapper-takes-result (fq468-g50-projection-native-wrapper-view) k outs)
         (and (equal (fq468-group-retirement-pin 'result-valid-seen k outs) 1)
              (equal (fq468-group-retirement-pin 'result-ready-seen k outs) 1)))
  :hints (("Goal" :in-theory (e/d (fq468-projection-wrapper-takes-result
                                   fq468-g50-projection-native-wrapper-view fq468-group-retirement-pin
                                   fq468-projection-tile-pin)
                                  (lhs-eval-zx nth))))
  :rule-classes nil))

(defthm fq468-g50-group-run-follows-the-done-receipts-and-data-handshakes
  (let* ((outs (fq468-outputs envs initst))
         (next (+ 2 k))
         (group (fq468-group-retirement-pin 'group-seen k outs))
         (groups (fq468-group-retirement-pin 'groups-seen k outs))
         (row (fq468-group-retirement-pin 'row-seen k outs))
         (column (fq468-group-retirement-pin 'column-seen k outs))
         (columns (fq468-group-retirement-pin 'columns-seen k outs))
         (weight (fq468-group-retirement-pin 'take-weight-seen k outs))
         (complete (fq468-group-done-ready k outs))
         (more (< (+ 1 group) groups))
         (wrapper (fq468-g50-projection-native-wrapper-view)))
    (implies (and (fq468-group-runs-on-clock k envs outs)
                  (implies complete (fq468-group-cursors-ready k outs)))
             (and (equal (fq468-group-retirement-pin 'phase-seen next outs) (if complete (if more 2 4) 3))
                  (equal (fq468-group-retirement-pin 'group-seen next outs) (if (and complete more) (+ 1 group) group))
                  (equal (fq468-group-retirement-pin 'row-seen next outs)
                         (+ row (if (fq468-projection-wrapper-takes-result wrapper k outs) 1 0)))
                  (equal (fq468-group-retirement-pin 'column-seen next outs)
                         (cond ((equal weight 0) column) ((equal (+ 1 column) columns) 0) (t (+ 1 column))))
                  (equal (fq468-group-retirement-pin 'saved-stream-seen next outs)
                         (if (and (not complete) (or (equal (fq468-group-retirement-pin 'saved-stream-seen k outs) 1)
                                                     (equal (fq468-group-retirement-pin 'take-stream-seen k outs) 1))) 1 0))
                  (equal (fq468-group-retirement-pin 'saved-engine-seen next outs)
                         (if (and (not complete) (or (equal (fq468-group-retirement-pin 'saved-engine-seen k outs) 1)
                                                     (equal (fq468-group-retirement-pin 'take-engine-seen k outs) 1))) 1 0)))))
  :hints (("Goal"
           :use (fq468-g50-group-run-applies-the-checked-register-update
                 (:instance fq468-group-result-and-wrapper-observe-the-same-handshake
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-group-run-next)
                           (fq468-outputs fq468-group-runs-on-clock fq468-group-done-ready
                            fq468-group-cursors-ready fq468-group-retirement-pin
                            fq468-g50-projection-native-wrapper-view fq468-projection-wrapper-takes-result))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-group-retirement-and-activation-use-the-same-cursors
  (let ((activation (fq468-projection-activation-ports-fsm-output-map))
        (prefetch (fq468-head-group-activation-clock-fsm-output-map)))
    (and (equal (fq468-group-retirement-pin 'phase-seen k outs)
                (fq468-frame-buffer-pin prefetch 'phase-seen k outs))
         (equal (fq468-group-retirement-pin 'group-seen k outs)
                (fq468-frame-buffer-pin activation 'group k outs))
         (equal (fq468-group-retirement-pin 'groups-seen k outs)
                (fq468-frame-buffer-pin activation 'groups k outs))
         (equal (fq468-group-retirement-pin 'column-seen k outs)
                (fq468-frame-buffer-pin activation 'column k outs))
         (equal (fq468-group-retirement-pin 'take-weight-seen k outs)
                (fq468-frame-buffer-pin activation 'weight-take k outs))))
  :hints (("Goal"
           :in-theory (e/d (fq468-group-retirement-pin fq468-projection-tile-pin fq468-frame-buffer-pin)
                           (lhs-eval-zx nth))))
  :rule-classes nil))

(local (defthm fq468-qualified-group-result-cursor-is-natural
  (implies (fq468-group-runs-on-clock k envs outs)
           (natp (fq468-group-retirement-pin 'row-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-group-runs-on-clock unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(defthm fq468-g50-retired-nonfinal-group-opens-the-next-group-with-resident-operands
  (let* ((outs (fq468-outputs envs initst))
         (next (+ 2 k))
         (activation (fq468-projection-activation-ports-fsm-output-map))
         (prefetch (fq468-head-group-activation-clock-fsm-output-map))
         (group (fq468-group-retirement-pin 'group-seen k outs))
         (groups (fq468-group-retirement-pin 'groups-seen k outs))
         (wrapper (fq468-g50-projection-native-wrapper-view)))
    (implies (and (fq468-group-runs-on-clock k envs outs)
                  (fq468-group-done-ready k outs)
                  (fq468-group-cursors-ready k outs)
                  (< (+ 1 group) groups)
                  (equal (fq468-group-retirement-pin 'take-weight-seen k outs) 0)
                  (not (fq468-projection-wrapper-takes-result wrapper k outs))
                  (fq468-g50-group-prefetch-clock k envs outs)
                  (fq468-g50-head-frame-in-projection-ram 256 k frame outs)
                  (fq468-g50-head-latch-has-its-column k frame outs))
             (and (equal (fq468-frame-buffer-pin prefetch 'phase-seen next outs) 2)
                  (equal (fq468-frame-buffer-pin activation 'group next outs) (+ 1 group))
                  (equal (fq468-frame-buffer-pin activation 'column next outs) 0)
                  (equal (fq468-group-retirement-pin 'row-seen next outs) (fq468-group-end-row k outs))
                  (equal (fq468-group-retirement-pin 'saved-stream-seen next outs) 0)
                  (equal (fq468-group-retirement-pin 'saved-engine-seen next outs) 0)
                  (fq468-g50-head-frame-in-projection-ram 256 next frame outs)
                  (fq468-g50-head-latch-has-its-column next frame outs))))
  :hints (("Goal"
           :use (fq468-g50-group-run-follows-the-done-receipts-and-data-handshakes
                 (:instance fq468-qualified-group-result-cursor-is-natural
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-group-retirement-and-activation-use-the-same-cursors
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-group-retirement-and-activation-use-the-same-cursors
                   (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-group-prefetch-preserves-the-frame-and-prepares-the-next-admission
                   (values frame)))
           :in-theory (e/d (fq468-group-cursors-ready fq468-projection-activation-final-beat)
                           (fq468-outputs fq468-group-runs-on-clock fq468-group-done-ready
                            fq468-group-retirement-pin fq468-group-end-row
                            fq468-g50-projection-native-wrapper-view fq468-projection-wrapper-takes-result
                            fq468-frame-buffer-pin fq468-g50-group-prefetch-clock
                            fq468-g50-head-frame-in-projection-ram fq468-g50-head-latch-has-its-column))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-group-before-retirement-window (n k envs outs)
  (if (zp n)
      t
    (let ((clock (+ k (* 2 (1- n)))))
      (and (fq468-group-before-retirement-window (1- n) k envs outs)
           (fq468-group-runs-on-clock clock envs outs)
           (not (fq468-group-done-ready clock outs))))))

(defthm fq468-g50-before-retirement-the-row-cursor-counts-accepted-wrapper-results
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (end (+ k (* 2 n)))
         (results (fq468-projection-wrapper-observed-results n k engine wrapper outs)))
    (implies (and (natp n) (natp k)
                  (natp (fq468-group-retirement-pin 'row-seen k outs))
                  (fq468-group-before-retirement-window n k envs outs))
             (and (equal (fq468-group-retirement-pin 'group-seen end outs)
                         (fq468-group-retirement-pin 'group-seen k outs))
                  (equal (fq468-group-retirement-pin 'row-seen end outs)
                         (+ (fq468-group-retirement-pin 'row-seen k outs) (len results)))
                  (implies (posp n) (equal (fq468-group-retirement-pin 'phase-seen end outs) 3)))))
  :hints (("Goal"
           :induct (fq468-group-before-retirement-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-group-runs-on-clock fq468-group-done-ready
                               fq468-group-retirement-pin fq468-group-cursors-ready
                               fq468-projection-wrapper-takes-result fq468-projection-result-wrapper-record
                               fq468-g50-projection-native-wrapper-view fq468-g50-projection-native-postscale-view)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-group-run-follows-the-done-receipts-and-data-handshakes
                   (k (+ k (* 2 (1- n))))))
           :do-not-induct t))
  :rule-classes nil)
