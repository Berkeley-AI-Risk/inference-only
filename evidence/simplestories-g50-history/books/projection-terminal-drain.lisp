(in-package "SV")

(include-book "projection-engine-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-tile-done (map k outs)
  (fq468-projection-tile-pin 'done map k outs))

(defund fq468-projection-tile-done-clock (map k outs)
  (let ((in (fq468-projection-tile-input map k outs))
        (st (fq468-projection-tile-state map k outs)))
    (equal (fq468-projection-tile-done map (+ 2 k) outs)
           (ftl-next-done (ftl-kill in) (ftl-begin in) (ftl-pv st) (ftl-pl st) (ftl-pg st)))))

(defun fq468-projection-tile-done-window (n k map outs)
  (if (zp n)
      t
    (and (fq468-projection-tile-done-window (1- n) k map outs)
         (fq468-projection-tile-done-clock map (+ k (* 2 (1- n))) outs))))

(local (defthm fq468-projection-tile-done-window-covers-the-clock
  (implies (and (natp n) (natp age) (< age n)
                (fq468-projection-tile-done-window n k map outs))
           (fq468-projection-tile-done-clock map (+ k (* 2 age)) outs))
  :hints (("Goal" :induct (fq468-projection-tile-done-window n k map outs)
           :expand ((fq468-projection-tile-done-window n k map outs))))
  :rule-classes nil))

(local (defthm fq468-projection-terminal-product-tag-has-a-witness
  (implies (pe-product-tag hist)
           (pe-witness (pe-product-tag hist) (cdr hist)))
  :hints (("Goal" :use ((:instance pe-the-tile-issue-tag-identifies-the-exact-earlier-accepted-beat
                                  (hist (cdr hist))))
           :in-theory (e/d (pe-product-tag) (pe-tag pe-the-tile-issue-tag-identifies-the-exact-earlier-accepted-beat))
           :do-not-induct t))
  :rule-classes nil))

(local (in-theory
        (disable fq468-projection-tile-done-window fq468-projection-tile-window fq468-projection-tile-history
                 fq468-projection-tile-input fq468-projection-tile-state ftl-mk-st ftl-mk-in
                 ftl-field-functions ftl-accept ftl-last ftl-kill ftl-begin pe-tag pe-state ftl-next)))

(defthm fq468-projection-tile-done-comes-from-an-accepted-terminal-beat
  (let* ((clock (+ k (* 2 n)))
         (initial (fq468-projection-tile-state map k outs))
         (hist (fq468-projection-tile-history n k map outs))
         (tag (pe-product-tag hist))
         (source (fq468-projection-tile-input map (+ k (* 2 (car tag))) outs)))
    (implies (and (natp k) (natp n) (pe-empty initial)
                  (fq468-projection-tile-window n k map outs)
                  (fq468-projection-tile-done-clock map clock outs)
                  (equal (fq468-projection-tile-done map (+ 2 clock) outs) 1))
             (and (natp (car tag)) (equal (+ (car tag) 17) n)
                  (equal (ftl-accept source) 1) (equal (ftl-last source) 1))))
  :hints (("Goal"
           :use ((:instance pe-the-issued-operands-and-pending-product-follow-the-beat-history-on-every-prefix
                            (hist (fq468-projection-tile-history n k map outs))
                            (initial (fq468-projection-tile-state map k outs)))
                 (:instance fq468-projection-terminal-product-tag-has-a-witness
                            (hist (fq468-projection-tile-history n k map outs)))
                 (:instance fq468-projection-tile-witness-recovers-the-sampled-acceptance
                            (tag (pe-product-tag (fq468-projection-tile-history n k map outs)))))
           :in-theory (enable fq468-projection-tile-done-clock ftl-next-done ftl-clr pe-product-inv)
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-tile-no-earlier-terminal (terminal k map outs)
  (if (zp terminal)
      t
    (let ((in (fq468-projection-tile-input map (+ k (* 2 (1- terminal))) outs)))
      (and (fq468-projection-tile-no-earlier-terminal (1- terminal) k map outs)
           (not (and (equal (ftl-accept in) 1) (equal (ftl-last in) 1)))))))

(local (defthm fq468-projection-tile-earliest-terminal-covers-its-prefix
  (implies (and (natp terminal) (natp age) (< age terminal)
                (fq468-projection-tile-no-earlier-terminal terminal k map outs))
           (let ((in (fq468-projection-tile-input map (+ k (* 2 age)) outs)))
             (not (and (equal (ftl-accept in) 1) (equal (ftl-last in) 1)))))
  :hints (("Goal" :induct (fq468-projection-tile-no-earlier-terminal terminal k map outs)
           :expand ((fq468-projection-tile-no-earlier-terminal terminal k map outs))))
  :rule-classes nil))

(defthm fq468-projection-tile-done-cannot-precede-the-final-retirement
  (implies (and (natp k) (posp sample) (natp terminal) (< sample (+ terminal 18))
                (pe-empty (fq468-projection-tile-state map k outs))
                (fq468-projection-tile-window (1- sample) k map outs)
                (fq468-projection-tile-done-window sample k map outs)
                (fq468-projection-tile-no-earlier-terminal terminal k map outs))
           (not (equal (fq468-projection-tile-done map (+ k (* 2 sample)) outs) 1)))
  :hints (("Goal"
           :use ((:instance fq468-projection-tile-done-window-covers-the-clock
                            (n sample) (age (1- sample)))
                 (:instance fq468-projection-tile-done-comes-from-an-accepted-terminal-beat
                            (n (1- sample)))
                 (:instance fq468-projection-tile-earliest-terminal-covers-its-prefix
                            (age (car (pe-product-tag (fq468-projection-tile-history (1- sample) k map outs))))))
           :in-theory (disable fq468-projection-tile-no-earlier-terminal)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-engine-drain-clock (engine tile k outs)
  (and (fq468-projection-engine-retirement-clock engine tile k outs)
       (implies (equal (fq468-projection-tile-pin 'tile-done-vector engine k outs) 15)
                (equal (fq468-projection-tile-done tile k outs) 1))))

(defun fq468-projection-engine-drain-window (n k engine tile outs)
  (if (zp n)
      t
    (and (fq468-projection-engine-drain-window (1- n) k engine tile outs)
         (fq468-projection-engine-drain-clock engine tile (+ k (* 2 (1- n))) outs))))

(local (defthm fq468-projection-engine-drain-window-covers-the-clock
  (implies (and (natp n) (natp age) (< age n)
                (fq468-projection-engine-drain-window n k engine tile outs))
           (fq468-projection-engine-drain-clock engine tile (+ k (* 2 age)) outs))
  :hints (("Goal" :induct (fq468-projection-engine-drain-window n k engine tile outs)
           :expand ((fq468-projection-engine-drain-window n k engine tile outs))))
  :rule-classes nil))

(local (defthm fq468-projection-tile-transition-window-covers-shorter-prefixes
  (implies (and (natp n) (natp earlier) (<= earlier n)
                (fq468-projection-tile-window n k tile outs))
           (fq468-projection-tile-window earlier k tile outs))
  :hints (("Goal" :induct (fq468-projection-tile-window n k tile outs)
           :in-theory (enable (:induction fq468-projection-tile-window))
           :expand ((fq468-projection-tile-window n k tile outs)
                    (fq468-projection-tile-window earlier k tile outs)
                    (fq468-projection-tile-window 0 k tile outs))))
  :rule-classes nil))

(local (defthm fq468-projection-tile-done-window-covers-shorter-prefixes
  (implies (and (natp n) (natp earlier) (<= earlier n)
                (fq468-projection-tile-done-window n k tile outs))
           (fq468-projection-tile-done-window earlier k tile outs))
  :hints (("Goal" :induct (fq468-projection-tile-done-window n k tile outs)
           :in-theory (enable (:induction fq468-projection-tile-done-window))
           :expand ((fq468-projection-tile-done-window n k tile outs)
                    (fq468-projection-tile-done-window earlier k tile outs)
                    (fq468-projection-tile-done-window 0 k tile outs))))
  :rule-classes nil))

(local (defthm fq468-projection-engine-all-done-is-impossible-before-terminal-retires
  (implies (and (natp k) (natp n) (natp terminal) (posp sample)
                (< sample (+ terminal 18)) (< sample n)
                (pe-empty (fq468-projection-tile-state tile k outs))
                (fq468-projection-tile-window n k tile outs)
                (fq468-projection-tile-done-window n k tile outs)
                (fq468-projection-tile-no-earlier-terminal terminal k tile outs)
                (fq468-projection-engine-drain-window n k engine tile outs))
           (not (equal (fq468-projection-tile-pin 'tile-done-vector engine (+ k (* 2 sample)) outs) 15)))
  :hints (("Goal"
           :use ((:instance fq468-projection-tile-done-cannot-precede-the-final-retirement (map tile))
                 (:instance fq468-projection-tile-transition-window-covers-shorter-prefixes (earlier (1- sample)))
                 (:instance fq468-projection-tile-done-window-covers-shorter-prefixes (earlier sample))
                 (:instance fq468-projection-engine-drain-window-covers-the-clock (age sample)))
           :in-theory (e/d (fq468-projection-engine-drain-clock)
                           (fq468-projection-engine-drain-window fq468-projection-tile-no-earlier-terminal))
           :do-not-induct t))
  :rule-classes nil))

(local (defun fq468-projection-terminal-drain-induct (elapsed)
  (if (or (zp elapsed) (equal elapsed 1)) nil
    (fq468-projection-terminal-drain-induct (1- elapsed)))))

(defthm fq468-projection-engine-stays-in-drain-through-the-done-sample
  (let* ((start (+ k (* 2 terminal)))
         (source (fq468-projection-tile-input tile start outs)))
    (implies (and (natp k) (natp n) (natp terminal) (posp elapsed)
                  (<= elapsed 18) (< (+ terminal elapsed) n)
                  (pe-empty (fq468-projection-tile-state tile k outs))
                  (fq468-projection-tile-window n k tile outs)
                  (fq468-projection-tile-done-window n k tile outs)
                  (fq468-projection-tile-no-earlier-terminal terminal k tile outs)
                  (fq468-projection-engine-drain-window n k engine tile outs)
                  (equal (fq468-projection-engine-phase engine start outs) 2)
                  (equal (ftl-accept source) 1) (equal (ftl-last source) 1))
             (equal (fq468-projection-engine-phase engine (+ k (* 2 (+ terminal elapsed))) outs) 3)))
  :hints (("Goal" :induct (fq468-projection-terminal-drain-induct elapsed)
           :in-theory (e/d (fq468-projection-engine-drain-clock fq468-projection-engine-retirement-clock)
                           (fq468-projection-engine-drain-window fq468-projection-tile-no-earlier-terminal)))
          ("Subgoal *1/1"
           :use ((:instance fq468-projection-engine-drain-window-covers-the-clock (age terminal))))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-engine-drain-window-covers-the-clock
                            (age (+ terminal (1- elapsed))))
                 (:instance fq468-projection-engine-all-done-is-impossible-before-terminal-retires
                            (sample (+ terminal (1- elapsed)))))))
  :rule-classes nil)

(defthm fq468-projection-engine-no-result-read-through-final-retirement
  (let* ((start (+ k (* 2 terminal)))
         (clock (+ k (* 2 (+ terminal elapsed))))
         (source (fq468-projection-tile-input tile start outs)))
    (implies (and (natp k) (natp n) (natp terminal) (natp elapsed)
                  (<= elapsed 18) (< (+ terminal elapsed) n)
                  (pe-empty (fq468-projection-tile-state tile k outs))
                  (fq468-projection-tile-window n k tile outs)
                  (fq468-projection-tile-done-window n k tile outs)
                  (fq468-projection-tile-no-earlier-terminal terminal k tile outs)
                  (fq468-projection-engine-drain-window n k engine tile outs)
                  (equal (fq468-projection-engine-phase engine start outs) 2)
                  (equal (ftl-accept source) 1) (equal (ftl-last source) 1))
             (equal (ftl-read (fq468-projection-tile-input tile clock outs)) 0)))
  :hints (("Goal"
           :use (fq468-projection-engine-stays-in-drain-through-the-done-sample
                 (:instance fq468-projection-engine-drain-window-covers-the-clock (age (+ terminal elapsed))))
           :in-theory (e/d (fq468-projection-engine-drain-clock fq468-projection-engine-retirement-clock)
                           (fq468-projection-engine-drain-window fq468-projection-tile-no-earlier-terminal ftl-read))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-surviving-terminal-admission-pulses-done
  (let* ((source (fq468-projection-tile-input tile (+ k (* 2 terminal)) outs))
         (retire (+ terminal 17))
         (clock (+ k (* 2 retire))))
    (implies (and (natp k) (natp terminal)
                  (pe-empty (fq468-projection-tile-state tile k outs))
                  (fq468-projection-tile-window retire k tile outs)
                  (fq468-projection-tile-done-clock tile clock outs)
                  (fq468-projection-row-admission-survives retire k 15 tile outs)
                  (equal (ftl-accept source) 1) (equal (ftl-last source) 1))
             (equal (fq468-projection-tile-done tile (+ 2 clock) outs) 1)))
  :hints (("Goal"
           :use ((:instance fq468-projection-tile-surviving-admission-writes-at-the-row-clock
                            (map tile) (age terminal) (row 15)))
           :in-theory (enable fq468-projection-row-admission-survives fq468-projection-tile-write-enabled
                              fq468-projection-tile-done-clock ftl-acc-write-p ftl-next-done ftl-clr)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-engine-drain-delivers-the-tile-done-pulse
  (let* ((start (+ k (* 2 terminal)))
         (source (fq468-projection-tile-input tile start outs)))
    (implies (and (natp k) (natp n) (natp terminal) (< (+ terminal 18) n)
                  (pe-empty (fq468-projection-tile-state tile k outs))
                  (fq468-projection-tile-window n k tile outs)
                  (fq468-projection-engine-pause-window n k engine tile outs)
                  (fq468-projection-tile-done-window n k tile outs)
                  (fq468-projection-tile-no-earlier-terminal terminal k tile outs)
                  (fq468-projection-engine-drain-window n k engine tile outs)
                  (equal (fq468-projection-engine-phase engine start outs) 2)
                  (equal (ftl-accept source) 1) (equal (ftl-last source) 1))
             (equal (fq468-projection-tile-done tile (+ k (* 2 (+ terminal 18))) outs) 1)))
  :hints (("Goal"
           :use ((:instance fq468-projection-engine-stays-in-drain-through-the-done-sample (elapsed 17))
                 (:instance fq468-projection-engine-drain-window-covers-the-clock (age (+ terminal 17)))
                 (:instance fq468-projection-engine-supplies-the-row-survival-condition-before-emit
                            (age (+ terminal 17)) (row 15))
                 (:instance fq468-projection-tile-transition-window-covers-shorter-prefixes (earlier (+ terminal 17)))
                 (:instance fq468-projection-tile-done-window-covers-the-clock (map tile) (age (+ terminal 17)))
                 fq468-projection-surviving-terminal-admission-pulses-done)
           :in-theory (e/d (fq468-projection-engine-drain-clock)
                           (fq468-projection-engine-drain-window fq468-projection-tile-no-earlier-terminal))
           :do-not-induct t))
  :rule-classes nil)
