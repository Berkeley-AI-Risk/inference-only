(in-package "SV")

(include-book "projection-row-admissions" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-engine-pause (map k outs)
  (fq468-projection-tile-pin 'weight-pause map k outs))

; The qualified interval excludes reset, a new start and cancellation. The
; progression equation itself still allows ordinary input and output stalls.
(defund fq468-projection-engine-pause-clock (engine tile k outs)
  (let* ((pause (fq468-projection-engine-pause engine k outs))
         (fire (fq468-projection-tile-pin 'weight-fire engine k outs))
         (in (fq468-projection-tile-input tile k outs)))
    (and (unsigned-byte-p 4 pause)
         (unsigned-byte-p 1 fire)
         (implies (equal fire 1) (equal pause 0))
         (equal (ftl-accept in) fire)
         (equal (ftl-kill in) 0)
         (equal (ftl-begin in) 0)
         (equal (fq468-projection-engine-pause engine (+ 2 k) outs)
                (cond ((equal fire 1) 15)
                      ((equal pause 0) 0)
                      (t (1- pause)))))))

(defun fq468-projection-engine-pause-window (n k engine tile outs)
  (if (zp n)
      t
    (and (fq468-projection-engine-pause-window (1- n) k engine tile outs)
         (fq468-projection-engine-pause-clock engine tile (+ k (* 2 (1- n))) outs))))

(local (defthm fq468-projection-engine-step-at-an-earlier-clock
  (implies (and (natp n) (natp age) (< age n)
                (fq468-projection-engine-pause-window n k engine tile outs))
           (fq468-projection-engine-pause-clock engine tile (+ k (* 2 age)) outs))
  :hints (("Goal" :induct (fq468-projection-engine-pause-window n k engine tile outs)
           :expand ((fq468-projection-engine-pause-window n k engine tile outs))))
  :rule-classes nil))

(local (in-theory
        (disable fq468-projection-engine-pause-window fq468-projection-tile-input
                 ftl-accept ftl-kill ftl-begin ftl-read ftl-clr)))

(local (defun fq468-projection-engine-pause-countdown-induct (elapsed)
  (if (zp elapsed) nil
    (fq468-projection-engine-pause-countdown-induct (1- elapsed)))))

(defthm fq468-projection-engine-counts-down-after-each-admission
  (implies (and (natp n) (natp age) (natp elapsed) (<= elapsed 15)
                (< (+ age elapsed) n)
                (fq468-projection-engine-pause-window n k engine tile outs)
                (equal (ftl-accept (fq468-projection-tile-input tile (+ k (* 2 age)) outs)) 1))
           (equal (fq468-projection-engine-pause engine (+ k (* 2 (+ 1 age elapsed))) outs)
                  (- 15 elapsed)))
  :hints (("Goal" :induct (fq468-projection-engine-pause-countdown-induct elapsed))
          ("Subgoal *1/1"
           :use (fq468-projection-engine-step-at-an-earlier-clock)
           :in-theory (enable fq468-projection-engine-pause-clock))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-engine-step-at-an-earlier-clock (age (+ age elapsed))))
           :in-theory (enable fq468-projection-engine-pause-clock)))
  :rule-classes nil)

(defthm fq468-projection-engine-forbids-a-second-admission-for-fifteen-clocks
  (let ((source (fq468-projection-tile-input tile (+ k (* 2 age)) outs))
        (later (fq468-projection-tile-input tile (+ k (* 2 (+ age delta))) outs)))
    (implies (and (natp n) (natp age) (posp delta) (<= delta 15) (< (+ age delta) n)
                  (fq468-projection-engine-pause-window n k engine tile outs)
                  (equal (ftl-accept source) 1))
             (and (equal (ftl-accept later) 0)
                  (equal (ftl-kill later) 0)
                  (equal (ftl-begin later) 0))))
  :hints (("Goal"
           :use ((:instance fq468-projection-engine-counts-down-after-each-admission
                            (elapsed (1- delta)))
                 (:instance fq468-projection-engine-step-at-an-earlier-clock (age (+ age delta))))
           :in-theory (enable fq468-projection-engine-pause-clock)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-engine-pause-keeps-the-admitted-beat-through-every-row
  (implies (and (natp n) (natp age) (natp row) (< row 16) (< (+ age row) n)
                (fq468-projection-engine-pause-window n k engine tile outs)
                (equal (ftl-accept (fq468-projection-tile-input tile (+ k (* 2 age)) outs)) 1))
           (fq468-projection-tile-continues-the-beat row age k tile outs))
  :hints (("Goal" :induct (fq468-projection-tile-continues-the-beat row age k tile outs)
           :in-theory (enable fq468-projection-tile-continues-the-beat ftl-clr))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-engine-forbids-a-second-admission-for-fifteen-clocks
                            (delta row)))))
  :rule-classes nil)

(defund fq468-projection-engine-phase (map k outs)
  (fq468-projection-tile-pin 'phase map k outs))

; A terminal weight transfer enters drain. Only all four tile done pins
; can leave drain. The read gate is closed until the emit phase.
(defund fq468-projection-engine-retirement-clock (engine tile k outs)
  (let* ((phase (fq468-projection-engine-phase engine k outs))
         (next (fq468-projection-engine-phase engine (+ 2 k) outs))
         (in (fq468-projection-tile-input tile k outs))
         (done (fq468-projection-tile-pin 'tile-done-vector engine k outs)))
    (and (implies (not (equal phase 4)) (equal (ftl-read in) 0))
         (implies (and (equal phase 2) (equal (ftl-accept in) 1) (equal (ftl-last in) 1))
                  (equal next 3))
         (implies (equal phase 3)
                  (equal next (if (equal done 15) 4 3))))))

(defthm fq468-projection-engine-no-read-before-the-drain-transition
  (let* ((phase (fq468-projection-engine-phase engine k outs))
         (next (fq468-projection-engine-phase engine (+ 2 k) outs))
         (tile-input (fq468-projection-tile-input tile k outs)))
    (implies (and (fq468-projection-engine-retirement-clock engine tile k outs)
                  (or (equal phase 3)
                      (and (equal phase 2) (equal (ftl-accept tile-input) 1)
                           (equal (ftl-last tile-input) 1))))
             (and (equal (ftl-read tile-input) 0)
                  (equal next (if (and (equal phase 3)
                                      (equal (fq468-projection-tile-pin 'tile-done-vector engine k outs) 15))
                                 4 3)))))
  :hints (("Goal" :in-theory (enable fq468-projection-engine-retirement-clock)))
  :rule-classes nil)

(defthm fq468-projection-engine-supplies-the-row-survival-condition-before-emit
  (let ((clock (+ k (* 2 age))))
    (implies (and (natp n) (natp age) (< age n) (natp row) (< row 16)
                  (fq468-projection-engine-pause-window n k engine tile outs)
                  (fq468-projection-engine-retirement-clock engine tile clock outs)
                  (not (equal (fq468-projection-engine-phase engine clock outs) 4)))
             (fq468-projection-row-admission-survives age k row tile outs)))
  :hints (("Goal"
           :use ((:instance fq468-projection-engine-pause-keeps-the-admitted-beat-through-every-row
                            (age (- age (+ row 2))))
                 (:instance fq468-projection-engine-step-at-an-earlier-clock
                            (age (- age (+ row 2))))
                 (:instance fq468-projection-engine-step-at-an-earlier-clock (age (1- age)))
                 fq468-projection-engine-step-at-an-earlier-clock)
           :in-theory (enable fq468-projection-row-admission-survives fq468-projection-engine-pause-clock
                              fq468-projection-engine-retirement-clock ftl-clr)
           :do-not-induct t))
  :rule-classes nil)
