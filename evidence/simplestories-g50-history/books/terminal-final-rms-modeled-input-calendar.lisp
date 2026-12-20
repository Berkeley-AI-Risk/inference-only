(in-package "SV")

(include-book "terminal-final-rms-input-block" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-input-cadence" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq468-final-rms-child-control-window-splits-at-a-clock-boundary
   (implies (and (natp before) (natp after) (natp k)
                 (fq468-final-rms-child-capture-control-window (+ before after) k envs outs))
            (and (fq468-final-rms-child-capture-control-window before k envs outs)
                 (fq468-final-rms-child-capture-control-window after (+ k (* 2 before)) envs outs)))
   :hints (("Goal"
            :induct (fq468-final-rms-child-capture-control-window before k envs outs)
            :in-theory (disable fq468-final-rms-child-capture-controls)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :expand ((fq468-final-rms-child-capture-control-window (+ before after) k envs outs))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-child-capture-window-concatenates-at-its-derived-row
   (implies (and (natp row) (natp k)
                 (fq468-final-rms-child-capture-window prefix row k envs outs)
                 (fq468-final-rms-child-capture-window
                  suffix (+ row (fq468-final-rms-accepted-rows prefix))
                  (+ k (* 2 (len prefix))) envs outs))
            (fq468-final-rms-child-capture-window (append prefix suffix) row k envs outs))
   :hints (("Goal"
            :induct (fq468-final-rms-child-capture-window prefix row k envs outs)
            :in-theory (disable fq468-final-rms-child-capture-clock)
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-a-lane-block-uses-34-control-clocks
   (implies (and (natp k) (fq468-final-rms-child-capture-control-window 34 k envs outs))
            (and (fq468-final-rms-child-capture-control-window 33 k envs outs)
                 (fq468-final-rms-child-capture-controls (+ 66 k) envs outs)))
   :hints (("Goal"
            :use ((:instance fq468-final-rms-child-control-window-splits-at-a-clock-boundary
                             (before 33) (after 1)))
            :expand ((fq468-final-rms-child-capture-control-window 1 (+ 66 k) envs outs)
                     (fq468-final-rms-child-capture-control-window 0 (+ 68 k) envs outs))
            :in-theory (disable fq468-final-rms-child-capture-control-window
                                fq468-final-rms-child-capture-controls)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defun fq468-final-rms-consecutive-capture-induct (n age row)
   (if (zp n)
       (list age row)
     (fq468-final-rms-consecutive-capture-induct (1- n) (+ 34 age) (+ 1 row)))))

(defthm fq468-g50-final-rms-modeled-lanes-establish-the-consecutive-child-capture-window
  (let* ((outs (fq468-outputs envs initst))
         (read (fq468-final-rms-lane-read-phase prep age))
         (ages (fq468-final-rms-consecutive-lane-ages n age)))
    (implies (and (natp n) (natp prep) (natp age) (natp row) (<= (+ row n) 256)
                  (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                  (fq468-g50-final-rms-ordered-lane-clocks ages row prep image envs outs)
                  (fq468-final-rms-child-capture-position row read outs)
                  (fq468-final-rms-child-capture-control-window (* 34 n) read envs outs))
             (fq468-final-rms-child-capture-window
              (fq468-final-rms-consecutive-input-schedule n) row read envs outs)))
  :hints (("Goal"
           :induct (fq468-final-rms-consecutive-capture-induct n age row)
           :in-theory (e/d (fq468-final-rms-lane-read-phase)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm
                            fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-modeled-lane-clocks
                            fq468-final-rms-child-capture-position fq468-final-rms-child-capture-control-window
                            fq468-final-rms-child-capture-window fq468-final-rms-child-capture-controls
                            acl2::ssv-repeat))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-final-rms-child-control-window-splits-at-a-clock-boundary
                            (before 34) (after (* 34 (1- n))) (k (fq468-final-rms-lane-read-phase prep age))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-a-lane-block-uses-34-control-clocks
                            (k (fq468-final-rms-lane-read-phase prep age)) (outs (fq468-outputs envs initst)))
                 fq468-g50-final-rms-one-modeled-lane-opens-exactly-its-child-input-clock
                 (:instance fq468-final-rms-child-capture-window-concatenates-at-its-derived-row
                            (prefix (append (acl2::ssv-repeat 33 nil) '(t)))
                            (suffix (fq468-final-rms-consecutive-input-schedule (1- n)))
                            (k (fq468-final-rms-lane-read-phase prep age)) (outs (fq468-outputs envs initst))))
           :do-not-induct t)
          ("Subgoal *1/1"
           :in-theory (enable fq468-final-rms-child-capture-window)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-final-rms-complete-modeled-lane-sequence-derives-the-normalizer-input-calendar
  (let* ((outs (fq468-outputs envs initst))
         (read (fq468-final-rms-lane-read-phase prep age))
         (ages (fq468-final-rms-consecutive-lane-ages 256 age))
         (clocks (* 34 256)))
    (implies (and (natp prep) (natp age)
                  (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                  (fq468-g50-final-rms-ordered-lane-clocks ages 0 prep image envs outs)
                  (fq468-final-rms-child-capture-position 0 read outs)
                  (fq468-final-rms-child-capture-control-window clocks read envs outs))
             (and (equal (fq468-final-rms-normalizer-input-calendar clocks read outs)
                         (fq468-g50-final-rms-offer-calendar ages prep))
                  (fq468-final-rms-child-capture-position 256 (+ read (* 2 clocks)) outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-modeled-lanes-establish-the-consecutive-child-capture-window
                            (n 256) (row 0))
                 (:instance fq468-g50-final-rms-child-capture-derives-the-accepted-input-calendar
                            (schedule (fq468-final-rms-consecutive-input-schedule 256))
                            (row 0) (k (fq468-final-rms-lane-read-phase prep age)))
                 (:instance fq468-final-rms-consecutive-input-calendar-matches-the-computed-offer-clocks (n 256)))
           :in-theory (e/d (fq468-outputs fq468-final-rms-lane-read-phase)
                           (fsm-eval g50-candidate-board-fsm
                            fq468-final-rms-consecutive-lane-ages fq468-final-rms-consecutive-input-schedule
                            (:e fq468-final-rms-consecutive-input-schedule)
                            fq468-final-rms-child-capture-position fq468-final-rms-child-capture-window
                            fq468-final-rms-child-capture-control-window
                            fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-ordered-lane-clocks
                            fq468-g50-final-rms-offer-calendar fq468-final-rms-scheduled-acceptance-clocks
                            fq468-final-rms-normalizer-input-calendar fq468-final-rms-accepted-rows len))
           :do-not-induct t))
  :rule-classes nil)
