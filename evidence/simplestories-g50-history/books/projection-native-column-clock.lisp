(in-package "SV")

(include-book "projection-native-parent-column" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-engine-column" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-native-columns-live (k envs outs)
  (and (fq468-projection-native-parent-column-clock k envs outs)
       (fq468-projection-native-adapter-column-clock k envs outs)
       (fq468-projection-native-engine-column-clock k envs outs)
       (not (equal (fq468-projection-engine-phase (fq468-g50-projection-native-engine-view) (+ 2 k) outs) 7))))

(local (defthm fq468-projection-live-column-clock-shares-the-engine-and-stream-ports
  (let ((cursor (fq468-projection-column-cursor-ports-fsm-output-map))
        (engine (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (and (equal (cadr (hons-get 'engine-take cursor)) (cadr (hons-get 'fire-seen engine)))
         (equal (cadr (hons-get 'last-seen cursor)) (cadr (hons-get 'last-seen engine)))))
  :hints (("Goal" :in-theory (enable fq468-projection-column-cursor-ports-fsm-output-map
                                    fq468-projection-engine-calendar-ports-fsm-output-map)))
  :rule-classes nil))

(local (defthm fq468-projection-live-column-has-one-transfer-and-marker
  (let* ((outs (fq468-outputs envs initst))
         (parent (fq468-g50-head-ranked-parent-view))
         (engine (fq468-g50-projection-native-engine-view))
         (cursor (fq468-projection-column-cursor-ports-fsm-output-map))
         (ports (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (implies (fq468-projection-native-column-transfer-clock k envs outs)
             (and (equal (fq468-projection-tile-pin 'weight-fire engine k outs)
                         (if (fq468-projection-parent-takes-column parent k outs) 1 0))
                  (equal (fq468-projection-tile-pin 'weight-take parent k outs)
                         (if (fq468-projection-parent-takes-column parent k outs) 1 0))
                  (equal (fq468-projection-tile-pin 'last-seen cursor k outs)
                         (fq468-projection-tile-pin 'last-seen ports k outs)))))
  :hints (("Goal"
           :use (fq468-projection-live-column-clock-shares-the-engine-and-stream-ports
                 fq468-g50-projection-ranked-parent-view-uses-the-cursor-ports
                 (:instance fq468-g50-projection-clean-adapter-shares-the-parent-and-engine-weight-transfer
                            (base-cycle k)))
           :in-theory (e/d (fq468-projection-native-column-transfer-clock fq468-projection-parent-takes-column
                            fq468-g50-projection-native-engine-view fq468-projection-tile-pin fq468-clock fq468-outputs
                            fq468-projection-engine-calendar-ports-fsm-output-map
                            fq468-projection-column-cursor-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-live-clock-implies-column-transfer-clock
  (implies (fq468-projection-native-columns-live k envs outs)
           (fq468-projection-native-column-transfer-clock k envs outs))
  :hints (("Goal" :in-theory (e/d (fq468-projection-native-columns-live fq468-projection-native-parent-column-clock)
                                    (fq468-projection-native-column-transfer-clock fq468-projection-native-column-release
                                     fq468-projection-native-adapter-column-clock fq468-projection-native-engine-column-clock
                                     fq468-projection-tile-pin fq468-projection-engine-phase))))
  :rule-classes nil))

(defmacro fq468-prove-native-column-clock (tile)
  (let* ((index (str::natstr tile))
         (prefix (concatenate 'string "FQ468-G50-PROJECTION-TILE-" index "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string prefix "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" index "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (take (intern-in-package-of-symbol (concatenate 'string prefix "ACCEPTS-THE-PARENT-COLUMN-ON-THE-SAME-CLOCK") 'fq468))
         (tags (intern-in-package-of-symbol (concatenate 'string prefix "COLUMN-TAGS-FOLLOW-THE-PHYSICAL-ENGINE-CURSOR") 'fq468))
         (input-tags (intern-in-package-of-symbol (concatenate 'string prefix "NATIVE-ROW-VIEW-USES-THE-COLUMN-TAGS") 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string prefix "PHYSICAL-CLOCK-ESTABLISHES-THE-LIVE-COLUMN-STEP") 'fq468))
         (view `(fq468-projection-native-row-view (,contacts) (,bank))))
    `(progn
       (local (defthm ,input-tags
         (and (equal (ftl-first (fq468-projection-tile-input ,view k outs))
                     (fq468-projection-tile-pin 'first-seen (,contacts) k outs))
              (equal (ftl-last (fq468-projection-tile-input ,view k outs))
                     (fq468-projection-tile-pin 'last-seen (,contacts) k outs)))
         :hints (("Goal" :in-theory (e/d (fq468-projection-tile-input fq468-projection-native-row-view
                                          fq468-projection-tile-pin ftl-field-functions ftl-mk-in)
                                         (lhs-eval-zx nth))))
         :rule-classes nil))
       (defthm ,step
         (let* ((outs (fq468-outputs envs initst))
                (parent (fq468-g50-head-ranked-parent-view))
                (engine (fq468-g50-projection-native-engine-view))
                (adapter (fq468-g50-projection-native-adapter-view)))
           (implies (and (fq468-projection-native-columns-live k envs outs)
                         (natp rank) (posp columns) (< rank columns)
                         (fq468-projection-columns-have-rank rank columns parent adapter engine k outs))
                    (fq468-projection-column-clock parent adapter engine ,view k outs)))
         :hints (("Goal"
                  :use (fq468-g50-parent-cursor-holds-on-stall-and-wraps-on-the-terminal-transfer
                        fq468-g50-adapter-cursor-enters-wait-on-the-accepted-stream-marker
                        fq468-g50-physical-column-counter-and-drain-follow-the-accepted-marker
                        fq468-projection-live-column-has-one-transfer-and-marker
                        (:instance fq468-projection-live-clock-implies-column-transfer-clock
                                   (outs (fq468-outputs envs initst)))
                        ,take ,tags (:instance ,input-tags (outs (fq468-outputs envs initst))))
                  :in-theory (e/d (fq468-projection-native-columns-live fq468-projection-columns-have-rank
                                   fq468-projection-column-clock fq468-projection-columns-open
                                   fq468-projection-parent-takes-column)
                                  (fq468-projection-native-parent-column-clock fq468-projection-native-adapter-column-clock
                                   fq468-projection-native-engine-column-clock fq468-projection-native-column-transfer-clock
                                   fq468-projection-tile-input fq468-projection-tile-pin fq468-projection-engine-phase
                                   fq468-projection-parent-column fq468-projection-engine-column fq468-outputs
                                   ftl-field-functions ftl-accept ftl-first ftl-last))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-native-column-clock 0)
(fq468-prove-native-column-clock 1)
(fq468-prove-native-column-clock 2)
(fq468-prove-native-column-clock 3)

(defun fq468-projection-native-live-column-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-live-column-window (1- n) k envs outs)
         (fq468-projection-native-columns-live (+ k (* 2 (1- n))) envs outs))))

(local (defthm fq468-projection-live-column-clock-is-in-weights
  (implies (fq468-projection-native-columns-live k envs outs)
           (equal (fq468-projection-engine-phase (fq468-g50-projection-native-engine-view) k outs) 2))
  :hints (("Goal" :in-theory (e/d (fq468-projection-native-columns-live fq468-projection-native-engine-column-clock
                                    fq468-g50-projection-native-engine-view fq468-projection-engine-phase
                                    fq468-projection-tile-pin)
                                   (fq468-projection-native-parent-column-clock fq468-projection-native-adapter-column-clock
                                    fq468-clock lhs-eval-zx nth unsigned-byte-p))))
  :rule-classes nil))

(defmacro fq468-prove-native-column-history (tile)
  (let* ((index (str::natstr tile))
         (prefix (concatenate 'string "FQ468-G50-PROJECTION-TILE-" index "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string prefix "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" index "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string prefix "PHYSICAL-CLOCK-ESTABLISHES-THE-LIVE-COLUMN-STEP") 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string prefix "PHYSICAL-CLOCKS-SUPPLY-THE-RANKED-COLUMN-WINDOW") 'fq468))
         (drain (intern-in-package-of-symbol (concatenate 'string prefix "RANKED-TERMINAL-TRANSFER-SUPPLIES-THE-PHYSICAL-DRAIN-ORIGIN") 'fq468))
         (view `(fq468-projection-native-row-view (,contacts) (,bank)))
         (parent '(fq468-g50-head-ranked-parent-view))
         (engine '(fq468-g50-projection-native-engine-view))
         (adapter '(fq468-g50-projection-native-adapter-view))
         (outs '(fq468-outputs envs initst))
         (prior-clock '(+ k (* 2 (1- n))))
         (prior-rank `(fq468-projection-column-rank (1- n) k ,parent ,outs)))
    `(progn
     (defthm ,history
       (implies (and (natp n) (natp k) (posp columns)
                     (fq468-projection-columns-have-rank 0 columns ,parent ,adapter ,engine k ,outs)
                     (fq468-projection-native-live-column-window n k envs ,outs))
                (fq468-projection-column-window n k ,parent ,adapter ,engine ,view ,outs))
       :hints (("Goal"
                :induct (fq468-projection-native-live-column-window n k envs ,outs)
                :in-theory (disable fq468-projection-native-columns-live fq468-projection-column-clock
                                    fq468-projection-columns-have-rank fq468-projection-column-rank
                                    fq468-projection-engine-phase fq468-outputs))
               ("Subgoal *1/2"
                :use ((:instance ,step (rank ,prior-rank) (k ,prior-clock))
                      (:instance fq468-projection-live-column-clock-is-in-weights (k ,prior-clock) (outs ,outs))
                      (:instance fq468-projection-column-cursors-follow-the-same-accepted-rank
                                 (n (1- n)) (parent ,parent) (adapter ,adapter) (engine ,engine) (tile ,view) (outs ,outs)))
                :in-theory (enable fq468-projection-columns-have-rank)
                :do-not-induct t))
       :rule-classes nil)
     (defthm ,drain
       (let* ((sample (+ k (* 2 terminal)))
              (in (fq468-projection-tile-input ,view sample ,outs)))
         (implies (and (natp n) (natp k) (natp terminal) (< terminal n) (posp columns)
                       (fq468-projection-columns-have-rank 0 columns ,parent ,adapter ,engine k ,outs)
                       (fq468-projection-native-live-column-window n k envs ,outs)
                       (equal (fq468-projection-column-rank terminal k ,parent ,outs) (1- columns))
                       (fq468-projection-parent-takes-column ,parent sample ,outs))
                  (and (equal (fq468-projection-engine-phase ,engine sample ,outs) 2)
                       (equal (ftl-accept in) 1)
                       (equal (ftl-last in) 1)
                       (fq468-projection-tile-no-earlier-terminal terminal k ,view ,outs))))
       :hints (("Goal"
                :use (,history (:instance fq468-projection-ranked-final-column-supplies-the-drain-origin
                                          (parent ,parent) (engine ,engine) (adapter ,adapter)
                                          (tile ,view) (outs ,outs)))
                :in-theory (disable fq468-projection-native-live-column-window fq468-projection-column-window
                                    fq468-projection-columns-have-rank fq468-projection-column-rank
                                    fq468-projection-parent-takes-column fq468-projection-engine-phase
                                    fq468-projection-tile-no-earlier-terminal fq468-projection-tile-input fq468-outputs
                                    ftl-field-functions ftl-accept ftl-last)
                :do-not-induct t))
       :rule-classes nil))))

(fq468-prove-native-column-history 0)
(fq468-prove-native-column-history 1)
(fq468-prove-native-column-history 2)
(fq468-prove-native-column-history 3)
