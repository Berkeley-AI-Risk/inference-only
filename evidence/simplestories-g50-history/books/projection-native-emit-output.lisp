(in-package "SV")

(include-book "projection-native-emit-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-issued-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthm fq468-g50-native-postscale-and-drain-observe-the-same-engine-phase
  (equal (fq468-projection-engine-phase (fq468-g50-projection-native-postscale-view) k outs)
         (fq468-projection-engine-phase (fq468-g50-projection-native-engine-view) k outs))
  :hints (("Goal" :in-theory (e/d (fq468-projection-engine-phase fq468-projection-tile-pin
                                    fq468-g50-projection-native-postscale-view fq468-g50-projection-native-engine-view)
                                   (lhs-eval-zx nth))))
  :rule-classes nil)

(defthm fq468-g50-first-native-emit-starts-at-row-zero-with-an-empty-scale-pipeline
  (let* ((outs (fq468-outputs envs initst))
         (scale (fq468-g50-projection-native-postscale-view))
         (emit (+ k (* 2 (+ terminal 19)))))
    (implies (and (fq468-projection-native-ranked-terminal k terminal columns envs outs)
                  (natp n) (< (+ terminal 18) n)
                  (fq468-projection-native-pause-window n k envs outs)
                  (fq468-projection-native-drain-window n k envs outs)
                  (fq468-native-projection-retirement-inputs 0 n k envs outs)
                  (fq468-native-projection-retirement-inputs 1 n k envs outs)
                  (fq468-native-projection-retirement-inputs 2 n k envs outs)
                  (fq468-native-projection-retirement-inputs 3 n k envs outs)
                  (natp prelude) (equal (+ 2 start (* 2 prelude)) emit)
                  (fq468-projection-native-postscale-start start envs outs)
                  (fq468-projection-native-postscale-prelude-window prelude (+ 2 start) envs outs))
             (and (equal (fq468-projection-engine-phase scale emit outs) 4)
                  (equal (fq468-projection-emit-count scale emit outs) 0)
                  (equal (fq468-projection-scale-captured-stages scale tiles emit outs) '(nil nil nil nil)))))
  :hints (("Goal"
           :use (fq468-g50-ranked-terminal-projection-enters-emit-after-all-four-tiles-retire
                 (:instance fq468-g50-native-postscale-enters-emit-with-zero-issue-rank-and-an-empty-pipeline
                            (k start) (n prelude))
                 (:instance fq468-g50-native-postscale-and-drain-observe-the-same-engine-phase
                            (k (+ k (* 2 (+ terminal 19)))) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-emit-count)
                           (fq468-outputs fq468-projection-native-ranked-terminal fq468-projection-native-retirement-window
                            fq468-projection-native-pause-window fq468-projection-native-drain-window
                            fq468-projection-native-postscale-start fq468-projection-native-postscale-prelude-window
                            fq468-projection-engine-phase fq468-projection-tile-pin fq468-projection-scale-captured-stages))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-native-emit-output-inputs (lanes k envs outs)
  (let* ((view (fq468-g50-projection-native-postscale-view))
         (base (fq468-projection-tile-pin 'row-base view k outs))
         (row (fq468-projection-tile-pin 'row-3 view k outs)))
    (and (fq468-projection-native-emit-inputs lanes k envs outs)
         (implies (fq468-projection-scale-valid 3 view k outs)
                  (and (unsigned-byte-p 13 base) (< (+ base row) 8192)
                       (unsigned-byte-p 50 (fq468-projection-tile-pin 'scale-result view k outs))
                       (unsigned-byte-p 8 (fq468-projection-tile-pin 'exp-3 view k outs)))))))

(defthm fq468-g50-native-emit-publishes-the-registered-result-only-on-a-valid-offer
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view)))
    (implies (fq468-projection-native-emit-output-inputs lanes k envs outs)
             (and (fq468-projection-scale-ready-clock view k outs)
                  (fq468-projection-scale-output-clock view k outs))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-advance-and-offer-follow-the-retirement-slot
                 (:instance fq468-g50-postscale-shares-one-advance-and-publishes-only-live-stage-three
                            (base-cycle k)))
           :in-theory (e/d (fq468-projection-native-emit-output-inputs fq468-projection-native-emit-inputs
                            fq468-projection-native-postscale-release fq468-projection-scale-output-clock
                            fq468-projection-scale-valid fq468-projection-engine-phase
                            fq468-g50-projection-native-postscale-view fq468-projection-tile-pin
                            fq468-clock fq468-outputs fq468-projection-postscale-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take logbitp
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-native-emit-output-window (n k lanes envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-emit-output-window (1- n) k lanes envs outs)
         (fq468-projection-native-emit-output-inputs lanes (+ k (* 2 (1- n))) envs outs))))

(defthm fq468-g50-native-emit-output-clocks-supply-the-physical-retirement-window
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view)))
    (implies (fq468-projection-native-emit-output-window n k lanes envs outs)
             (fq468-projection-scale-retirement-window n k view outs)))
  :hints (("Goal" :induct (fq468-projection-native-emit-output-window n k lanes envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-native-emit-output-inputs
                               fq468-projection-scale-ready-clock fq468-projection-scale-output-clock))
          ("Subgoal *1/2" :use ((:instance fq468-g50-native-emit-publishes-the-registered-result-only-on-a-valid-offer
                                          (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(local (defthm fq468-projection-native-postscale-count-and-issue-use-the-physical-issue-ports
  (let ((counter (fq468-g50-projection-native-postscale-view))
        (ports (fq468-projection-tile-issue-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'issue-row counter)) (cadr (hons-get 'ordinal-seen ports)))
         (equal (cadr (hons-get 'issue counter)) (cadr (hons-get 'issue-seen ports)))))
  :hints (("Goal" :in-theory (enable fq468-g50-projection-native-postscale-view
                                     fq468-projection-tile-issue-edge-fsm-output-map
                                     fq468-projection-postscale-ports-fsm-output-map)))
  :rule-classes nil))

(defmacro fq468-prove-native-emit-row (tile)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string stem "NATIVE-ROW-READ-SHARES-THE-METADATA-READ-PORTS") 'fq468))
         (row (intern-in-package-of-symbol (concatenate 'string stem "NATIVE-EMIT-ISSUE-READS-THE-PHYSICAL-RANKED-ROW") 'fq468))
         (view `(fq468-projection-native-row-view (,contacts) (,bank))))
    `(progn
       (local (defthm ,alias
         (let ((row ,view)
               (meta (fq468-g50-projection-metadata-tile-view ,tile)))
           (and (equal (cadr (hons-get 'read row)) (cadr (hons-get 'read-seen meta)))
                (equal (cadr (hons-get 'read-row row)) (cadr (hons-get 'read-row-seen meta)))))
         :hints (("Goal" :in-theory (enable fq468-projection-native-row-view
                                            fq468-g50-projection-metadata-tile-view ,contacts ,bank)))
         :rule-classes nil))
       (defthm ,row
         (let* ((outs (fq468-outputs envs initst))
                (engine (fq468-g50-projection-native-postscale-view))
                (count (fq468-projection-emit-count engine k outs))
                (issue (fq468-projection-tile-pin 'issue engine k outs)))
           (implies (fq468-projection-native-emit-inputs lanes k envs outs)
                    (and (equal (ftl-read (fq468-projection-tile-input ,view k outs)) issue)
                         (implies (equal issue 1)
                                  (and (unsigned-byte-p 6 count)
                                       (equal (fq468-projection-tile-pin 'read-row ,view k outs) (loghead 4 count)))))))
         :hints (("Goal"
                  :use (,alias fq468-projection-native-postscale-count-and-issue-use-the-physical-issue-ports
                        fq468-g50-native-emit-counts-ordered-issues-and-stops-on-the-last-retirement
                        (:instance fq468-g50-projection-issued-ordinal-supplies-the-metadata-read-row
                                   (tile ,tile) (outs (fq468-outputs envs initst))))
                  :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-emit-clock
                                   fq468-projection-emit-count fq468-projection-tile-input fq468-projection-tile-pin
                                   ftl-mk-in ftl-field-functions unsigned-byte-p integer-range-p)
                                  (fq468-outputs fq468-projection-native-postscale-release fq468-projection-scale-valid
                                   fq468-projection-scale-takes-result fq468-projection-scale-flush
                                   fq468-projection-scale-advance fq468-projection-engine-phase
                                   lhs-eval-zx nth loghead))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-native-emit-row 0)
(fq468-prove-native-emit-row 1)
(fq468-prove-native-emit-row 2)
(fq468-prove-native-emit-row 3)
