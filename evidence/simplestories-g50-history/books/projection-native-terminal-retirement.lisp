(in-package "SV")

(include-book "projection-native-drain-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-native-ranked-terminal (k terminal columns envs outs)
  (let ((parent (fq468-g50-head-ranked-parent-view))
        (adapter (fq468-g50-projection-native-adapter-view))
        (engine (fq468-g50-projection-native-engine-view)))
    (and (natp k) (natp terminal) (posp columns)
         (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
         (fq468-projection-native-live-column-window (+ 1 terminal) k envs outs)
         (equal (fq468-projection-column-rank terminal k parent outs) (1- columns))
         (fq468-projection-parent-takes-column parent (+ k (* 2 terminal)) outs))))

(defund fq468-projection-native-retirement-window (n k contacts constraints product bank envs outs)
  (and (pe-empty (fq468-projection-tile-state (fq468-projection-native-row-view contacts bank) k outs))
       (fq468-projection-native-tile-window n k contacts constraints product envs outs)
       (fq468-projection-native-done-window n k contacts constraints envs outs)))

(defmacro fq468-native-projection-retirement-inputs (tile n k envs outs)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-CONSTRAINTS") 'fq468))
         (product (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-G50-PROJECTION-PRODUCT-TILE-" suffix "-PORTS-FSM-CONSTRAINTS") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468)))
    `(fq468-projection-native-retirement-window ,n ,k (,contacts) (,constraints) (,product) (,bank) ,envs ,outs)))

(defmacro fq468-prove-native-ranked-terminal-retirement (tile)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (row-view `(fq468-projection-native-row-view (,contacts) (,bank)))
         (done-view `(fq468-projection-native-done-view (,contacts) (,bank)))
         (origin (intern-in-package-of-symbol (concatenate 'string stem "RANKED-TERMINAL-TRANSFER-SUPPLIES-THE-PHYSICAL-DRAIN-ORIGIN") 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-CLOCK-WINDOW-IMPLEMENTS-THE-TILE-HISTORY") 'fq468))
         (done (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-CLOCKS-SUPPLY-THE-DONE-WINDOW") 'fq468))
         (pause (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-ENGINE-CLOCKS-SUPPLY-THE-PAUSE-WINDOW") 'fq468))
         (drain (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-ENGINE-CLOCKS-SUPPLY-THE-DRAIN-WINDOW") 'fq468))
         (result (intern-in-package-of-symbol (concatenate 'string stem "RANKED-TERMINAL-RETIREMENT-PULSES-DONE-BEFORE-READS") 'fq468))
         (engine '(fq468-g50-projection-native-engine-view))
         (outs '(fq468-outputs envs initst)))
    `(defthm ,result
       (let ((done-sample (+ k (* 2 (+ terminal 18))))
             (sample (+ k (* 2 (+ terminal elapsed)))))
         (implies (and (fq468-projection-native-ranked-terminal k terminal columns envs ,outs)
                       (natp n) (< (+ terminal 18) n)
                       (fq468-projection-native-pause-window n k envs ,outs)
                       (fq468-projection-native-drain-window n k envs ,outs)
                       (fq468-native-projection-retirement-inputs ,tile n k envs ,outs))
                  (and (equal (fq468-projection-tile-done ,done-view done-sample ,outs) 1)
                       (equal (fq468-projection-engine-phase ,engine done-sample ,outs) 3)
                       (implies (and (natp elapsed) (<= elapsed 18))
                                (equal (ftl-read (fq468-projection-tile-input ,row-view sample ,outs)) 0)))))
       :hints (("Goal"
                :use (,history ,done ,pause ,drain (:instance ,origin (n (+ 1 terminal)))
                      (:instance fq468-projection-engine-drain-delivers-the-tile-done-pulse
                                 (engine ,engine) (tile ,done-view) (outs ,outs))
                      (:instance fq468-projection-engine-stays-in-drain-through-the-done-sample
                                 (engine ,engine) (tile ,done-view) (outs ,outs) (elapsed 18))
                      (:instance fq468-projection-engine-no-result-read-through-final-retirement
                                 (engine ,engine) (tile ,done-view) (outs ,outs)))
                :in-theory (e/d (fq468-projection-native-ranked-terminal fq468-projection-native-retirement-window)
                               (fq468-outputs fq468-projection-columns-have-rank fq468-projection-column-rank
                                (:executable-counterpart fq468-projection-native-done-view)
                                (:executable-counterpart fq468-projection-native-row-view)
                                fq468-projection-parent-takes-column fq468-projection-native-live-column-window
                                fq468-projection-native-tile-window fq468-projection-native-done-window
                                fq468-projection-native-pause-window fq468-projection-native-drain-window
                                fq468-projection-tile-no-earlier-terminal fq468-projection-tile-window
                                fq468-projection-tile-done-window fq468-projection-engine-pause-window
                                fq468-projection-engine-drain-window fq468-projection-tile-done
                                fq468-projection-tile-input fq468-projection-tile-state fq468-projection-engine-phase
                                pe-empty ftl-accept ftl-last ftl-read))
                :do-not-induct t))
       :rule-classes nil)))

(fq468-prove-native-ranked-terminal-retirement 0)
(fq468-prove-native-ranked-terminal-retirement 1)
(fq468-prove-native-ranked-terminal-retirement 2)
(fq468-prove-native-ranked-terminal-retirement 3)

(defmacro fq468-native-retirement-done (tile sample outs)
  (let* ((suffix (str::natstr tile))
         (contacts (intern-in-package-of-symbol
                    (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol
                (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468)))
    `(fq468-projection-tile-done (fq468-projection-native-done-view (,contacts) (,bank)) ,sample ,outs)))

(local (defthm fq468-projection-guarded-done-view-pins-are-the-engine-done-inputs
  (let ((map (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (and (equal (fq468-native-retirement-done 0 k outs) (fq468-projection-tile-pin 'done-0-seen map k outs))
         (equal (fq468-native-retirement-done 1 k outs) (fq468-projection-tile-pin 'done-1-seen map k outs))
         (equal (fq468-native-retirement-done 2 k outs) (fq468-projection-tile-pin 'done-2-seen map k outs))
         (equal (fq468-native-retirement-done 3 k outs) (fq468-projection-tile-pin 'done-3-seen map k outs))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-tile-done fq468-projection-tile-pin
                                    fq468-projection-native-done-view fq468-projection-engine-calendar-ports-fsm-output-map)
                                   (lhs-eval-zx nth))))
  :rule-classes nil))

(local (defthm fq468-projection-native-drain-window-supplies-the-sampled-engine-inputs
  (let ((sample (+ k (* 2 age))))
    (implies (and (natp n) (natp age) (< age n) (fq468-projection-native-drain-window n k envs outs))
             (and (fq468-projection-native-engine-drain-inputs sample envs outs)
                  (unsigned-byte-p 4 (fq468-projection-tile-pin
                                      'tile-done-vector (fq468-g50-projection-native-engine-view) sample outs)))))
  :hints (("Goal" :induct (fq468-projection-native-drain-window n k envs outs)
           :in-theory (e/d (fq468-projection-native-drain-inputs fq468-projection-native-engine-drain-inputs
                            fq468-g50-projection-native-engine-view fq468-projection-tile-pin)
                           (fq468-projection-native-engine-gate-inputs fq468-projection-native-engine-release
                            fq468-projection-native-engine-column-clock fq468-projection-engine-phase
                            lhs-eval-zx nth unsigned-byte-p))))
  :rule-classes nil))

(defthm fq468-g50-ranked-terminal-projection-enters-emit-after-all-four-tiles-retire
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-engine-view))
         (done (+ k (* 2 (+ terminal 18)))))
    (implies (and (fq468-projection-native-ranked-terminal k terminal columns envs outs)
                  (natp n) (< (+ terminal 18) n)
                  (fq468-projection-native-pause-window n k envs outs)
                  (fq468-projection-native-drain-window n k envs outs)
                  (fq468-native-projection-retirement-inputs 0 n k envs outs)
                  (fq468-native-projection-retirement-inputs 1 n k envs outs)
                  (fq468-native-projection-retirement-inputs 2 n k envs outs)
                  (fq468-native-projection-retirement-inputs 3 n k envs outs))
             (and (equal (fq468-projection-engine-phase engine done outs) 3)
                  (equal (fq468-projection-tile-pin 'tile-done-vector engine done outs) 15)
                  (equal (fq468-projection-engine-phase engine (+ 2 done) outs) 4))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-tile-0-ranked-terminal-retirement-pulses-done-before-reads (elapsed 0))
                 (:instance fq468-g50-projection-tile-1-ranked-terminal-retirement-pulses-done-before-reads (elapsed 0))
                 (:instance fq468-g50-projection-tile-2-ranked-terminal-retirement-pulses-done-before-reads (elapsed 0))
                 (:instance fq468-g50-projection-tile-3-ranked-terminal-retirement-pulses-done-before-reads (elapsed 0))
                 (:instance fq468-projection-guarded-done-view-pins-are-the-engine-done-inputs
                            (k (+ k (* 2 (+ terminal 18)))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-native-drain-window-supplies-the-sampled-engine-inputs
                            (age (+ terminal 18)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-physical-engine-done-vector-is-complete-iff-each-tile-is-done
                            (k (+ k (* 2 (+ terminal 18)))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-physical-engine-leaves-drain-exactly-on-four-done-pins
                            (k (+ k (* 2 (+ terminal 18))))))
           :in-theory (e/d (fq468-projection-native-ranked-terminal)
                           (fq468-projection-native-retirement-window fq468-projection-columns-have-rank
                            fq468-projection-native-live-column-window fq468-projection-column-rank
                            fq468-projection-parent-takes-column fq468-projection-native-pause-window
                            fq468-projection-native-drain-window fq468-projection-native-engine-drain-inputs
                            fq468-outputs fq468-projection-tile-done fq468-projection-engine-phase
                            fq468-projection-tile-pin unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
