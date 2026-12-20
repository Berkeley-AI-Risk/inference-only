(in-package "SV")

(include-book "projection-native-row-admissions" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-parent-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-closed-column-suffix-covers-shorter-prefixes
  (implies (and (natp n) (natp prefix) (<= prefix n)
                (fq468-projection-native-closed-column-suffix n live lanes k envs outs))
           (fq468-projection-native-closed-column-suffix prefix live lanes k envs outs))
  :hints (("Goal" :induct (fq468-projection-native-closed-column-suffix n live lanes k envs outs)
           :in-theory (disable fq468-projection-native-column-closed)))
  :rule-classes nil))

(local (defthm fq468-projection-model-parent-operands-cover-shorter-prefixes
  (implies (and (natp n) (natp prefix) (<= prefix n)
                (fq468-projection-parent-operand-window n k parent xs stripes outs))
           (fq468-projection-parent-operand-window prefix k parent xs stripes outs))
  :hints (("Goal" :induct (fq468-projection-parent-operand-window n k parent xs stripes outs)
           :in-theory (disable fq468-projection-parent-takes-column)))
  :rule-classes nil))

(defthm fq468-g50-ranked-terminal-keeps-its-complete-column-count-at-each-later-prefix
  (let* ((outs (fq468-outputs envs initst))
         (parent (fq468-g50-head-ranked-parent-view))
         (live (+ 1 terminal)))
    (implies (and (fq468-projection-native-ranked-terminal k terminal columns envs outs)
                  (natp n) (natp prefix) (<= live prefix) (<= prefix n)
                  (fq468-projection-native-closed-column-suffix n live lanes k envs outs))
             (equal (fq468-projection-column-rank prefix k parent outs) columns)))
  :hints (("Goal"
           :use ((:instance fq468-projection-closed-column-suffix-covers-shorter-prefixes
                            (live (+ 1 terminal)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-native-closed-column-suffix-keeps-the-last-accepted-rank
                            (n prefix) (live (+ 1 terminal)))
                 (:instance fq468-projection-column-rank-adds-the-next-acceptance
                            (n terminal) (parent (fq468-g50-head-ranked-parent-view))
                            (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-native-ranked-terminal)
                           (fq468-outputs fq468-projection-native-live-column-window fq468-projection-native-closed-column-suffix
                            fq468-projection-column-rank fq468-projection-columns-have-rank fq468-projection-parent-takes-column))
           :do-not-induct t))
  :rule-classes nil)

(defmacro fq468-prove-native-ranked-dot (tile)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (dot-stem (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-CONSTRAINTS") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string dot-stem "FSM-OUTPUT-MAP") 'fq468))
         (bank-constraints (intern-in-package-of-symbol (concatenate 'string dot-stem "FSM-CONSTRAINTS") 'fq468))
         (phase-window (intern-in-package-of-symbol
                        (concatenate 'string stem "DRAIN-AND-EMIT-EXTEND-THE-RANKED-COLUMN-WINDOW") 'fq468))
         (admission-window (intern-in-package-of-symbol
                            (concatenate 'string stem "NATIVE-ENGINE-CLOCKS-SUPPLY-THE-COMPLETE-ROW-ADMISSION-WINDOW") 'fq468))
         (tile-window (intern-in-package-of-symbol
                       (concatenate 'string stem "PHYSICAL-CLOCK-WINDOW-IMPLEMENTS-THE-TILE-HISTORY") 'fq468))
         (parent-window (intern-in-package-of-symbol
                         (concatenate 'string stem "NATIVE-CLOCKS-ESTABLISH-THE-PARENT-OPERAND-WINDOW") 'fq468))
         (dot (intern-in-package-of-symbol (concatenate 'string stem "ISSUED-DOT-IS-THE-RANKED-MODEL-DOT") 'fq468))
         (result (intern-in-package-of-symbol
                  (concatenate 'string stem "COMPLETE-RANKED-ENGINE-EPOCH-SUPPLIES-THE-ISSUED-MODEL-DOT") 'fq468))
         (parent '(fq468-g50-head-ranked-parent-view))
         (outs '(fq468-outputs envs initst))
         (row `(loghead 4 (fq468-projection-tile-pin 'ordinal-seen (fq468-projection-tile-issue-edge-fsm-output-map)
                                                    (+ k (* 2 n)) ,outs))))
    `(defthm ,result
       (let* ((issue (+ k (* 2 n)))
              (map (fq468-projection-tile-issue-edge-fsm-output-map))
              (ordinal (fq468-projection-tile-pin 'ordinal-seen map issue ,outs))
              (row (loghead 4 ordinal)))
         (implies
          (and (natp n) (< (+ terminal 18) n)
               (fq468-projection-native-ranked-terminal k terminal 256 envs ,outs)
               (fq468-projection-native-closed-column-suffix n (+ 1 terminal) lanes k envs ,outs)
               (fq468-projection-native-pause-window n k envs ,outs)
               (fq468-projection-native-drain-window n k envs ,outs)
               (fq468-native-projection-retirement-inputs ,tile n k envs ,outs)
               (fq468-projection-native-parent-window n (,contacts) (,constraints) k envs ,outs)
               (fq468-projection-native-accumulator-window n k row (,bank) (,bank-constraints) envs ,outs)
               (fq468-projection-parent-operand-window n k ,parent xs stripes ,outs)
               (fq468-clock (,bank-constraints) issue envs ,outs)
               (equal (fq468-projection-tile-pin 'issue-seen map issue ,outs) 1)
               (unsigned-byte-p 6 ordinal) (equal (logtail 4 ordinal) ,tile)
               (equal (len xs) 256) (equal (len stripes) 256)
               (true-listp xs) (true-listp stripes) (fq468-projection-a16-list-p xs))
          (equal (logext 35 (fq468-projection-tile-pin 'dot-seen (fq468-g50-projection-selected-postscale-view ,tile)
                                                      (+ 2 issue) ,outs))
                 (acl2::ssv-dot xs stripes ordinal))))
       :hints (("Goal"
                :use ((:instance ,phase-window (live (+ 1 terminal)) (columns 256))
                      (:instance ,admission-window (prefix n) (columns 256) (row ,row))
                      ,tile-window ,parent-window
                      (:instance ,dot (parent ,parent) (row ,row)
                                 (adapter (fq468-g50-projection-native-adapter-view))
                                 (engine (fq468-g50-projection-native-engine-view)))
                      (:instance fq468-g50-ranked-terminal-keeps-its-complete-column-count-at-each-later-prefix
                                 (prefix (nfix (- n (+ ,row 2)))) (columns 256))
                      (:instance fq468-projection-model-parent-operands-cover-shorter-prefixes
                                 (prefix (nfix (- n (+ ,row 2)))) (parent ,parent) (outs ,outs)))
                :in-theory (e/d (fq468-projection-native-ranked-terminal fq468-projection-native-retirement-window
                                 unsigned-byte-p integer-range-p)
                                (fq468-outputs fq468-projection-tile-pin fq468-projection-tile-state
                                 fq468-projection-native-parent-window fq468-projection-native-accumulator-window
                                 fq468-projection-native-pause-window fq468-projection-native-drain-window
                                 fq468-projection-native-live-column-window fq468-projection-native-closed-column-suffix
                                 fq468-projection-native-tile-window fq468-projection-native-done-window
                                 fq468-projection-columns-have-rank fq468-projection-column-rank
                                 fq468-projection-column-window fq468-projection-tile-window
                                 fq468-projection-parent-takes-column fq468-projection-tile-parent-window
                                 fq468-projection-parent-operand-window fq468-projection-row-admission-window
                                 fq468-projection-a16-list-p fq468-clock loghead logtail logext acl2::ssv-dot
                                 pe-empty))
                :do-not-induct t))
       :rule-classes nil)))

(fq468-prove-native-ranked-dot 0)
(fq468-prove-native-ranked-dot 1)
(fq468-prove-native-ranked-dot 2)
(fq468-prove-native-ranked-dot 3)
