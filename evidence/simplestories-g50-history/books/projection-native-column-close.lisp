(in-package "SV")

(include-book "projection-native-column-close-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-terminal-retirement" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-emit-output" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-native-column-closed (lanes k envs outs)
  (let* ((ports (fq468-projection-column-close-ports-fsm-output-map))
         (phase (fq468-projection-tile-pin 'phase-seen ports k outs)))
    (and (fq468-clock (fq468-projection-column-close-ports-fsm-constraints) k envs outs)
         (equal (fq468-projection-tile-pin 'adapter-seen ports k outs) 3)
         (or (and (equal phase 3) (fq468-projection-native-engine-drain-inputs k envs outs))
             (and (equal phase 4) (fq468-projection-native-emit-inputs lanes k envs outs))))))

(local (defthm fq468-projection-closed-column-views-share-the-ports
  (let ((ports (fq468-projection-column-close-ports-fsm-output-map))
        (cursor (fq468-projection-column-cursor-ports-fsm-output-map))
        (calendar (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (and (equal (cadr (hons-get 'parent-take ports)) (cadr (hons-get 'take-seen cursor)))
         (equal (cadr (hons-get 'engine-take ports)) (cadr (hons-get 'engine-take cursor)))
         (equal (cadr (hons-get 'phase-seen ports)) (cadr (hons-get 'phase-seen calendar)))))
  :hints (("Goal" :in-theory (enable fq468-projection-column-close-ports-fsm-output-map
                                   fq468-projection-column-cursor-ports-fsm-output-map
                                   fq468-projection-engine-calendar-ports-fsm-output-map)))
  :rule-classes nil))

(local (defthm fq468-projection-closed-column-first-sample-has-no-overrides
  (implies (and (natp k) (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-projection-emit-clock-keeps-weights-closed
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-projection-native-emit-inputs lanes k envs outs)
             (not (equal (fq468-projection-engine-phase (fq468-g50-projection-native-engine-view) (+ 2 k) outs) 2))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-counts-ordered-issues-and-stops-on-the-last-retirement
                 (:instance fq468-g50-native-postscale-and-drain-observe-the-same-engine-phase
                            (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-emit-clock)
                           (fq468-outputs fq468-projection-native-emit-inputs fq468-projection-engine-phase
                            fq468-g50-projection-native-postscale-view fq468-g50-projection-native-engine-view
                            fq468-projection-emit-count fq468-projection-scale-takes-result fq468-projection-tile-pin
                            fq468-projection-scale-flush fq468-projection-scale-advance))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-closed-column-clock-has-no-parent-transfer-or-engine-admission
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-engine-view))
         (parent (fq468-g50-head-ranked-parent-view))
         (cursor (fq468-projection-column-cursor-ports-fsm-output-map)))
    (implies (fq468-projection-native-column-closed lanes k envs outs)
             (and (not (fq468-projection-parent-takes-column parent k outs))
                  (equal (fq468-projection-tile-pin 'engine-take cursor k outs) 0)
                  (not (equal (fq468-projection-engine-phase engine k outs) 2))
                  (not (equal (fq468-projection-engine-phase engine (+ 2 k) outs) 2)))))
  :hints (("Goal"
           :use (fq468-projection-closed-column-views-share-the-ports
                 fq468-g50-projection-ranked-parent-view-uses-the-cursor-ports
                 fq468-projection-closed-column-first-sample-has-no-overrides
                 (:instance fq468-g50-projection-wait-and-drain-or-emit-block-column-transfers
                            (base-cycle k))
                 fq468-g50-physical-engine-leaves-drain-exactly-on-four-done-pins
                 fq468-projection-emit-clock-keeps-weights-closed)
           :in-theory (e/d (fq468-projection-native-column-closed fq468-clock fq468-outputs
                            fq468-projection-tile-pin fq468-projection-parent-takes-column
                            fq468-g50-projection-native-engine-view fq468-projection-engine-phase
                            fq468-projection-engine-calendar-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            fq468-projection-native-emit-inputs fq468-projection-native-engine-drain-inputs
                            svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            acl2::take-of-1
                            lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-native-closed-column-suffix (n live lanes k envs outs)
  (if (or (zp n) (<= n (nfix live)))
      t
    (and (fq468-projection-native-closed-column-suffix (1- n) live lanes k envs outs)
         (fq468-projection-native-column-closed lanes (+ k (* 2 (1- n))) envs outs))))

(local (defthm fq468-projection-column-window-adds-one-clock
  (implies (posp n)
           (equal (fq468-projection-column-window n k parent adapter engine tile outs)
                  (and (fq468-projection-column-window (1- n) k parent adapter engine tile outs)
                       (fq468-projection-column-clock parent adapter engine tile (+ k (* 2 (1- n))) outs))))
  :hints (("Goal" :expand ((fq468-projection-column-window n k parent adapter engine tile outs))))
  :rule-classes nil))

(defthm fq468-g50-native-closed-column-suffix-keeps-the-last-accepted-rank
  (let* ((outs (fq468-outputs envs initst))
         (parent (fq468-g50-head-ranked-parent-view)))
    (implies (and (natp n) (natp live) (<= live n)
                  (fq468-projection-native-closed-column-suffix n live lanes k envs outs))
             (equal (fq468-projection-column-rank n k parent outs)
                    (fq468-projection-column-rank live k parent outs))))
  :hints (("Goal" :induct (fq468-projection-native-closed-column-suffix n live lanes k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-native-column-closed
                               fq468-projection-parent-takes-column fq468-projection-column-rank))
          ("Subgoal *1/2" :use ((:instance fq468-g50-closed-column-clock-has-no-parent-transfer-or-engine-admission
                                           (k (+ k (* 2 (1- n)))))
                                 (:instance fq468-projection-column-rank-adds-the-next-acceptance
                                            (n (1- n)) (outs (fq468-outputs envs initst))
                                            (parent (fq468-g50-head-ranked-parent-view))))
           :do-not-induct t))
  :rule-classes nil)

(defmacro fq468-prove-native-column-close (tile)
  (let* ((prefix (concatenate 'string "FQ468-G50-PROJECTION-TILE-" (str::natstr tile) "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string prefix "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol
                (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" (str::natstr tile) "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (ports (intern-in-package-of-symbol (concatenate 'string prefix "CLOSED-COLUMN-ACCEPT-PORT") 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string prefix "CLOSED-CLOCK-EXTENDS-THE-COLUMN-HISTORY") 'fq468))
         (window (intern-in-package-of-symbol (concatenate 'string prefix "DRAIN-AND-EMIT-EXTEND-THE-RANKED-COLUMN-WINDOW") 'fq468))
         (live-window (intern-in-package-of-symbol (concatenate 'string prefix "PHYSICAL-CLOCKS-SUPPLY-THE-RANKED-COLUMN-WINDOW") 'fq468))
         (view `(fq468-projection-native-row-view (,contacts) (,bank)))
         (parent '(fq468-g50-head-ranked-parent-view))
         (adapter '(fq468-g50-projection-native-adapter-view))
         (engine '(fq468-g50-projection-native-engine-view))
         (outs '(fq468-outputs envs initst)))
    `(progn
       (local (defthm ,ports
         (let ((cursor (fq468-projection-column-cursor-ports-fsm-output-map)))
           (equal (cadr (hons-get 'accept-seen (,contacts)))
                  (cadr (hons-get 'engine-take cursor))))
         :hints (("Goal" :in-theory (enable ,contacts fq468-projection-column-cursor-ports-fsm-output-map)))
         :rule-classes nil))
       (defthm ,step
         (implies (fq468-projection-native-column-closed lanes k envs ,outs)
                  (fq468-projection-column-clock ,parent ,adapter ,engine ,view k ,outs))
         :hints (("Goal"
                  :use (,ports fq468-g50-closed-column-clock-has-no-parent-transfer-or-engine-admission)
                  :in-theory (e/d (fq468-projection-column-clock fq468-projection-columns-open
                                   fq468-projection-tile-input fq468-projection-native-row-view
                                   fq468-projection-tile-pin ftl-mk-in ftl-field-functions)
                                  (fq468-outputs fq468-projection-native-column-closed fq468-projection-parent-takes-column
                                   fq468-projection-engine-phase lhs-eval-zx nth logext))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,window
         (implies (and (natp n) (natp live) (<= live n) (natp k) (posp columns)
                       (fq468-projection-columns-have-rank 0 columns ,parent ,adapter ,engine k ,outs)
                       (fq468-projection-native-live-column-window live k envs ,outs)
                       (fq468-projection-native-closed-column-suffix n live lanes k envs ,outs))
                  (fq468-projection-column-window n k ,parent ,adapter ,engine ,view ,outs))
         :hints (("Goal" :induct (fq468-projection-native-closed-column-suffix n live lanes k envs ,outs)
                  :in-theory (disable fq468-outputs fq468-projection-native-column-closed
                                      fq468-projection-native-live-column-window fq468-projection-columns-have-rank
                                      fq468-projection-column-clock fq468-projection-column-window))
                 ("Subgoal *1/2" :use ((:instance ,step (k (+ k (* 2 (1- n)))))
                                       (:instance fq468-projection-column-window-adds-one-clock
                                                  (parent ,parent) (adapter ,adapter) (engine ,engine)
                                                  (tile ,view) (outs ,outs)))
                  :do-not-induct t)
                 ("Subgoal *1/1" :use ((:instance ,live-window (n live)))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-native-column-close 0)
(fq468-prove-native-column-close 1)
(fq468-prove-native-column-close 2)
(fq468-prove-native-column-close 3)
