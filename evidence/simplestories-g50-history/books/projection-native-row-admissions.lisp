(in-package "SV")

(include-book "projection-native-column-close" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (in-theory (disable fq468-outputs fq468-projection-tile-input
                           fq468-projection-native-done-view fq468-projection-native-row-view
                           (:executable-counterpart fq468-projection-native-done-view)
                           (:executable-counterpart fq468-projection-native-row-view)
                           ftl-field-functions ftl-accept ftl-read ftl-kill ftl-begin)))

(local (defthm fq468-projection-row-beat-continuation-uses-the-same-tile-inputs
  (equal (fq468-projection-tile-continues-the-beat row age k (fq468-projection-native-done-view contacts bank) outs)
         (fq468-projection-tile-continues-the-beat row age k (fq468-projection-native-row-view contacts bank) outs))
  :hints (("Goal"
           :induct (fq468-projection-tile-continues-the-beat row age k (fq468-projection-native-done-view contacts bank) outs))
          ("Subgoal *1/2" :do-not-induct t))))

(local (defthm fq468-projection-row-survival-uses-the-same-tile-inputs
  (equal (fq468-projection-row-admission-survives age k row (fq468-projection-native-done-view contacts bank) outs)
         (fq468-projection-row-admission-survives age k row (fq468-projection-native-row-view contacts bank) outs))
  :hints (("Goal" :in-theory (e/d (fq468-projection-row-admission-survives)
                                    (fq468-projection-tile-continues-the-beat))
           :do-not-induct t))))

(local (defthm fq468-projection-column-inputs-cover-an-earlier-clock
  (implies (and (natp n) (natp age) (< age n)
                (fq468-projection-native-live-column-window n k envs outs))
           (fq468-projection-native-columns-live (+ k (* 2 age)) envs outs))
  :hints (("Goal" :induct (fq468-projection-native-live-column-window n k envs outs)))
  :rule-classes nil))

(local (defthm fq468-projection-live-weight-window-is-before-emit
  (implies (and (natp n) (natp age) (< age n)
                (fq468-projection-native-live-column-window n k envs outs))
           (equal (fq468-projection-engine-phase (fq468-g50-projection-native-engine-view)
                                                 (+ k (* 2 age)) outs)
                  2))
  :hints (("Goal"
           :use fq468-projection-column-inputs-cover-an-earlier-clock
           :in-theory (e/d (fq468-projection-native-columns-live fq468-projection-native-engine-column-clock
                            fq468-g50-projection-native-engine-view fq468-projection-engine-phase
                            fq468-projection-tile-pin)
                           (fq468-projection-native-live-column-window
                            fq468-projection-native-parent-column-clock fq468-projection-native-adapter-column-clock
                            fq468-clock lhs-eval-zx nth unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-closed-suffix-covers-an-earlier-clock
  (implies (and (natp n) (natp age) (< age n) (natp live) (<= live age)
                (fq468-projection-native-closed-column-suffix n live lanes k envs outs))
           (fq468-projection-native-column-closed lanes (+ k (* 2 age)) envs outs))
  :hints (("Goal" :induct (fq468-projection-native-closed-column-suffix n live lanes k envs outs)))
  :rule-classes nil))

(local (defthm fq468-projection-admitted-row-clock-observes-the-pause-step
  (implies (and (natp n) (natp age) (< age n)
                (fq468-projection-engine-pause-window n k engine tile outs))
           (fq468-projection-engine-pause-clock engine tile (+ k (* 2 age)) outs))
  :hints (("Goal" :induct (fq468-projection-engine-pause-window n k engine tile outs)))
  :rule-classes nil))

(local (defthm fq468-projection-admitted-row-clock-observes-the-drain-step
  (implies (and (natp n) (natp age) (< age n)
                (fq468-projection-engine-drain-window n k engine tile outs))
           (fq468-projection-engine-drain-clock engine tile (+ k (* 2 age)) outs))
  :hints (("Goal" :induct (fq468-projection-engine-drain-window n k engine tile outs)))
  :rule-classes nil))

(local (defthm fq468-projection-pause-supplies-row-survival-with-read-disabled
  (let ((clock (+ k (* 2 age))))
    (implies (and (natp n) (natp age) (< age n) (natp row) (< row 16)
                  (fq468-projection-engine-pause-window n k engine tile outs)
                  (equal (ftl-read (fq468-projection-tile-input tile clock outs)) 0))
             (fq468-projection-row-admission-survives age k row tile outs)))
  :hints (("Goal"
           :use ((:instance fq468-projection-engine-pause-keeps-the-admitted-beat-through-every-row
                            (age (- age (+ row 2))))
                 (:instance fq468-projection-admitted-row-clock-observes-the-pause-step (age (- age (+ row 2))))
                 (:instance fq468-projection-admitted-row-clock-observes-the-pause-step (age (1- age)))
                 fq468-projection-admitted-row-clock-observes-the-pause-step)
           :in-theory (e/d (fq468-projection-row-admission-survives fq468-projection-engine-pause-clock ftl-clr)
                           (fq468-projection-engine-pause-window fq468-projection-tile-continues-the-beat))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-row-window-adds-one-clock
  (implies (posp prefix)
           (equal (fq468-projection-row-admission-window prefix k row tile outs)
                  (and (fq468-projection-row-admission-window (1- prefix) k row tile outs)
                       (fq468-projection-row-admission-survives (1- prefix) k row tile outs))))
  :hints (("Goal" :expand ((fq468-projection-row-admission-window prefix k row tile outs))))
  :rule-classes nil))

(defmacro fq468-prove-native-row-admissions (tile)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol
                (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (closed (intern-in-package-of-symbol (concatenate 'string stem "CLOSED-CLOCK-CANNOT-ADMIT-A-ROW") 'fq468))
         (column-clock (intern-in-package-of-symbol (concatenate 'string stem "CLOSED-CLOCK-EXTENDS-THE-COLUMN-HISTORY") 'fq468))
         (pause (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-ENGINE-CLOCKS-SUPPLY-THE-PAUSE-WINDOW") 'fq468))
         (drain (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-ENGINE-CLOCKS-SUPPLY-THE-DRAIN-WINDOW") 'fq468))
         (retire (intern-in-package-of-symbol (concatenate 'string stem "RANKED-TERMINAL-RETIREMENT-PULSES-DONE-BEFORE-READS") 'fq468))
         (survives (intern-in-package-of-symbol (concatenate 'string stem "EACH-ADMITTED-ROW-RETIRES-BEFORE-EMIT") 'fq468))
         (window (intern-in-package-of-symbol (concatenate 'string stem "NATIVE-ENGINE-CLOCKS-SUPPLY-THE-COMPLETE-ROW-ADMISSION-WINDOW") 'fq468))
         (row-view `(fq468-projection-native-row-view (,contacts) (,bank)))
         (done-view `(fq468-projection-native-done-view (,contacts) (,bank)))
         (engine '(fq468-g50-projection-native-engine-view))
         (outs '(fq468-outputs envs initst))
         (epoch `((fq468-projection-native-ranked-terminal k terminal columns envs ,outs)
                  (natp n) (< (+ terminal 18) n)
                  (fq468-projection-native-closed-column-suffix n (+ 1 terminal) lanes k envs ,outs)
                  (fq468-projection-native-pause-window n k envs ,outs)
                  (fq468-projection-native-drain-window n k envs ,outs)
                  (fq468-native-projection-retirement-inputs ,tile n k envs ,outs))))
    `(progn
       (local (defthm ,closed
         (implies (fq468-projection-native-column-closed lanes sample envs ,outs)
                  (equal (ftl-accept (fq468-projection-tile-input ,row-view sample ,outs)) 0))
         :hints (("Goal" :use ((:instance ,column-clock (k sample))
                              (:instance fq468-g50-closed-column-clock-has-no-parent-transfer-or-engine-admission (k sample)))
                  :in-theory (enable fq468-projection-column-clock)
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,survives
         (implies (and ,@epoch (natp age) (< age n) (natp row) (< row 16))
                  (fq468-projection-row-admission-survives age k row ,row-view ,outs))
         :hints (("Goal"
                  :cases ((<= age terminal) (<= age (+ terminal 18)))
                  :use (,pause ,drain
                        (:instance ,retire (elapsed (- age terminal)))
                        (:instance fq468-projection-live-weight-window-is-before-emit
                                   (n (+ 1 terminal)) (outs ,outs))
                        (:instance fq468-projection-admitted-row-clock-observes-the-drain-step
                                   (engine ,engine) (tile ,done-view) (outs ,outs))
                        (:instance fq468-projection-pause-supplies-row-survival-with-read-disabled
                                   (engine ,engine) (tile ,done-view) (outs ,outs))
                        (:instance fq468-projection-closed-suffix-covers-an-earlier-clock
                                   (live (+ 1 terminal)) (age (- age (+ row 2))) (outs ,outs))
                        (:instance ,closed (sample (+ k (* 2 (- age (+ row 2)))))))
                  :in-theory (e/d (fq468-projection-native-ranked-terminal
                                   fq468-projection-engine-drain-clock fq468-projection-engine-retirement-clock
                                   fq468-projection-row-admission-survives)
                                  (fq468-projection-native-pause-window fq468-projection-native-drain-window
                                   fq468-projection-engine-pause-window fq468-projection-engine-drain-window
                                   fq468-projection-native-retirement-window fq468-projection-native-closed-column-suffix
                                   fq468-projection-native-live-column-window fq468-projection-tile-continues-the-beat
                                   fq468-projection-columns-have-rank fq468-projection-column-rank
                                   fq468-projection-parent-takes-column fq468-projection-engine-phase
                                   (:executable-counterpart fq468-projection-native-done-view)
                                   (:executable-counterpart fq468-projection-native-row-view)))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,window
         (implies (and ,@epoch (natp prefix) (<= prefix n) (natp row) (< row 16))
                  (fq468-projection-row-admission-window prefix k row ,row-view ,outs))
         :hints (("Goal" :induct (fq468-projection-row-admission-window prefix k row ,row-view ,outs)
                  :in-theory (disable fq468-projection-native-ranked-terminal
                                      fq468-projection-native-closed-column-suffix
                                      fq468-projection-native-pause-window fq468-projection-native-drain-window
                                      fq468-projection-native-retirement-window
                                      fq468-projection-row-admission-survives))
                 ("Subgoal *1/2"
                  :use ((:instance ,survives (age (1- prefix)))
                        (:instance fq468-projection-row-window-adds-one-clock
                                   (tile ,row-view) (outs ,outs)))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-native-row-admissions 0)
(fq468-prove-native-row-admissions 1)
(fq468-prove-native-row-admissions 2)
(fq468-prove-native-row-admissions 3)
