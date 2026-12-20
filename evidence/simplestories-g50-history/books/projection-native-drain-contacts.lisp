(in-package "SV")

(include-book "projection-native-engine-drain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(local (defthm fq468-projection-slice-a-defined-done-bit
  (implies (and (integerp vector) (natp index))
           (equal (4vec-concat 1 (4vec-rsh index vector) 0)
                  (loghead 1 (logtail index vector))))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec-rsh 4vec-shift-core
                                    4vec 4vec->upper 4vec->lower 2vec 2vec-p 2vec->val
                                    logtail bitops::expt-2-is-ash)))))

(local (defthm fq468-projection-sample-a-defined-done-bit
  (implies (and (integerp (lhs-eval-zx vector env)) (natp index))
           (equal (lhs-eval-zx (lhs-concat 1 (lhs-rsh index vector) nil) env)
                  (loghead 1 (logtail index (lhs-eval-zx vector env)))))
  :hints (("Goal" :in-theory (e/d (2vec 4vec) (lhs-eval-zx lhs-concat lhs-rsh loghead logtail))))
  :rule-classes nil))

(defthm fq468-g50-physical-engine-observes-each-bit-of-the-four-done-vector
  (let* ((map (fq468-projection-engine-calendar-ports-fsm-output-map))
         (done (fq468-projection-tile-pin 'done-seen map k outs)))
    (implies (unsigned-byte-p 4 done)
             (and (equal (fq468-projection-tile-pin 'done-0-seen map k outs) (loghead 1 done))
                  (equal (fq468-projection-tile-pin 'done-1-seen map k outs) (loghead 1 (logtail 1 done)))
                  (equal (fq468-projection-tile-pin 'done-2-seen map k outs) (loghead 1 (logtail 2 done)))
                  (equal (fq468-projection-tile-pin 'done-3-seen map k outs) (loghead 1 (logtail 3 done))))))
  :hints (("Goal"
           :use (fq468-g50-projection-engine-done-vector-is-the-four-tile-pulses
                 (:instance fq468-projection-sample-a-defined-done-bit
                            (vector (cadr (hons-get 'done-seen (fq468-projection-engine-calendar-ports-fsm-output-map))))
                            (env (nth k outs)) (index 0))
                 (:instance fq468-projection-sample-a-defined-done-bit
                            (vector (cadr (hons-get 'done-seen (fq468-projection-engine-calendar-ports-fsm-output-map))))
                            (env (nth k outs)) (index 1))
                 (:instance fq468-projection-sample-a-defined-done-bit
                            (vector (cadr (hons-get 'done-seen (fq468-projection-engine-calendar-ports-fsm-output-map))))
                            (env (nth k outs)) (index 2))
                 (:instance fq468-projection-sample-a-defined-done-bit
                            (vector (cadr (hons-get 'done-seen (fq468-projection-engine-calendar-ports-fsm-output-map))))
                            (env (nth k outs)) (index 3)))
           :in-theory (e/d (fq468-projection-tile-pin)
                           (lhs-eval-zx lhs-concat lhs-rsh nth loghead logtail))
           :do-not-induct t))
  :rule-classes nil)

(local (fgl::def-fgl-thm fq468-projection-four-defined-done-bits-are-all-set
  (implies (unsigned-byte-p 4 vector)
           (iff (equal vector 15)
                (and (equal (loghead 1 vector) 1)
                     (equal (loghead 1 (logtail 1 vector)) 1)
                     (equal (loghead 1 (logtail 2 vector)) 1)
                     (equal (loghead 1 (logtail 3 vector)) 1))))
  :rule-classes nil))

(defthm fq468-g50-physical-engine-done-vector-is-complete-iff-each-tile-is-done
  (let* ((map (fq468-projection-engine-calendar-ports-fsm-output-map))
         (engine (fq468-g50-projection-native-engine-view))
         (done (fq468-projection-tile-pin 'tile-done-vector engine k outs)))
    (implies (unsigned-byte-p 4 done)
             (iff (equal done 15)
                  (and (equal (fq468-projection-tile-pin 'done-0-seen map k outs) 1)
                       (equal (fq468-projection-tile-pin 'done-1-seen map k outs) 1)
                       (equal (fq468-projection-tile-pin 'done-2-seen map k outs) 1)
                       (equal (fq468-projection-tile-pin 'done-3-seen map k outs) 1)))))
  :hints (("Goal"
           :use (fq468-g50-physical-engine-observes-each-bit-of-the-four-done-vector
                 (:instance fq468-projection-four-defined-done-bits-are-all-set
                            (vector (fq468-projection-tile-pin 'tile-done-vector
                                      (fq468-g50-projection-native-engine-view) k outs))))
           :in-theory (e/d (fq468-g50-projection-native-engine-view fq468-projection-tile-pin)
                           (lhs-eval-zx nth unsigned-byte-p loghead logtail))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-native-drain-inputs (k envs outs)
  (let ((engine (fq468-g50-projection-native-engine-view)))
    (and (fq468-projection-native-engine-gate-inputs k envs outs)
         (fq468-projection-native-engine-drain-inputs k envs outs)
         (implies (equal (fq468-projection-engine-phase engine k outs) 2)
                  (and (fq468-projection-native-engine-column-clock k envs outs)
                       (not (equal (fq468-projection-engine-phase engine (+ 2 k) outs) 7)))))))

(defun fq468-projection-native-drain-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-drain-window (1- n) k envs outs)
         (fq468-projection-native-drain-inputs (+ k (* 2 (1- n))) envs outs))))

(defun fq468-projection-native-pause-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-pause-window (1- n) k envs outs)
         (fq468-projection-native-engine-pause-inputs (+ k (* 2 (1- n))) envs outs))))

(local (defthm fq468-projection-drain-inputs-have-a-four-bit-done-vector
  (implies (fq468-projection-native-drain-inputs k envs outs)
           (unsigned-byte-p 4 (fq468-projection-tile-pin 'tile-done-vector
                                (fq468-g50-projection-native-engine-view) k outs)))
  :hints (("Goal" :in-theory (e/d (fq468-projection-native-drain-inputs
                                    fq468-projection-native-engine-drain-inputs fq468-g50-projection-native-engine-view
                                    fq468-projection-tile-pin)
                                   (fq468-projection-native-engine-release fq468-projection-native-engine-gate-inputs
                                    fq468-projection-native-engine-column-clock fq468-projection-engine-phase
                                    lhs-eval-zx nth unsigned-byte-p))))
  :rule-classes nil))

(local (defthm fq468-projection-engine-pause-inputs-hold-all-begin-pins-low
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (implies (fq468-projection-native-engine-pause-inputs k envs outs)
             (and (equal (fq468-projection-tile-pin 'begin-0 map k outs) 0)
                  (equal (fq468-projection-tile-pin 'begin-1 map k outs) 0)
                  (equal (fq468-projection-tile-pin 'begin-2 map k outs) 0)
                  (equal (fq468-projection-tile-pin 'begin-3 map k outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-engine-starts-tiles-with-an-accepted-legal-descriptor (base-cycle k)))
           :in-theory (e/d (fq468-projection-native-engine-pause-inputs fq468-projection-native-engine-gate-inputs
                            fq468-projection-native-engine-release fq468-projection-tile-pin fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil))

(defmacro fq468-prove-native-engine-contacts (tile)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (accept (intern-in-package-of-symbol (concatenate 'string "ACCEPT-" suffix) 'fq468))
         (read (intern-in-package-of-symbol (concatenate 'string "READ-" suffix) 'fq468))
         (begin (intern-in-package-of-symbol (concatenate 'string "BEGIN-" suffix) 'fq468))
         (done (intern-in-package-of-symbol (concatenate 'string "DONE-" suffix "-SEEN") 'fq468))
         (tags (intern-in-package-of-symbol (concatenate 'string stem "COLUMN-TAGS-FOLLOW-THE-PHYSICAL-ENGINE-CURSOR") 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string stem "NATIVE-DRAIN-CONTROLS-SHARE-THE-TILE-PINS") 'fq468))
         (pause (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-ENGINE-CLOCK-ESTABLISHES-THE-PAUSE-EQUATION") 'fq468))
         (drain (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-ENGINE-CLOCK-ESTABLISHES-THE-DRAIN-EQUATION") 'fq468))
         (pause-window (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-ENGINE-CLOCKS-SUPPLY-THE-PAUSE-WINDOW") 'fq468))
         (drain-window (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-ENGINE-CLOCKS-SUPPLY-THE-DRAIN-WINDOW") 'fq468))
         (view `(fq468-projection-native-done-view (,contacts) (,bank)))
         (engine '(fq468-g50-projection-native-engine-view)))
    `(progn
       (local (defthm ,alias
         (let ((view ,view)
               (ports (fq468-projection-engine-calendar-ports-fsm-output-map)))
           (and (equal (cadr (hons-get 'accept view)) (cadr (hons-get ',accept ports)))
                (equal (cadr (hons-get 'read view)) (cadr (hons-get ',read ports)))
                (equal (cadr (hons-get 'kill view)) (cadr (hons-get 'kill-seen ports)))
                (equal (cadr (hons-get 'begin view)) (cadr (hons-get ',begin ports)))
                (equal (cadr (hons-get 'done view)) (cadr (hons-get ',done ports)))
                (equal (cadr (hons-get 'last view)) (cadr (hons-get 'last-seen (,contacts))))))
         :hints (("Goal" :in-theory (enable fq468-projection-native-done-view fq468-projection-native-row-view
                                            fq468-projection-engine-calendar-ports-fsm-output-map ,bank ,contacts)))
         :rule-classes nil))
       (defthm ,pause
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-engine-pause-inputs k envs outs)
                    (fq468-projection-engine-pause-clock ,engine ,view k outs)))
         :hints (("Goal"
                  :use (,alias fq468-projection-engine-pause-inputs-hold-all-begin-pins-low
                        fq468-g50-physical-engine-shares-the-admission-and-result-read-gates
                        fq468-g50-physical-engine-pause-counts-the-clocks-between-admissions)
                  :in-theory (e/d (fq468-projection-engine-pause-clock fq468-projection-native-engine-pause-inputs
                                   fq468-projection-tile-input fq468-projection-tile-pin fq468-g50-projection-native-engine-view
                                   ftl-field-functions ftl-mk-in)
                                  (fq468-outputs fq468-projection-native-engine-gate-inputs
                                   fq468-projection-engine-pause lhs-eval-zx nth unsigned-byte-p))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,drain
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-drain-inputs k envs outs)
                    (fq468-projection-engine-drain-clock ,engine ,view k outs)))
         :hints (("Goal"
                  :use (,alias ,tags
                        fq468-g50-physical-engine-leaves-drain-exactly-on-four-done-pins
                        fq468-g50-physical-engine-shares-the-admission-and-result-read-gates
                        fq468-g50-physical-column-counter-and-drain-follow-the-accepted-marker
                        (:instance fq468-projection-drain-inputs-have-a-four-bit-done-vector (outs (fq468-outputs envs initst)))
                        (:instance fq468-g50-physical-engine-done-vector-is-complete-iff-each-tile-is-done
                                   (outs (fq468-outputs envs initst))))
                  :in-theory (e/d (fq468-projection-engine-drain-clock fq468-projection-engine-retirement-clock
                                   fq468-projection-native-drain-inputs fq468-projection-native-engine-read
                                   fq468-projection-tile-input fq468-projection-tile-done fq468-projection-tile-pin
                                   fq468-projection-engine-phase fq468-g50-projection-native-engine-view
                                   ftl-field-functions ftl-mk-in)
                                  (fq468-outputs fq468-projection-native-engine-gate-inputs
                                   fq468-projection-native-engine-drain-inputs fq468-projection-native-engine-column-clock
                                   fq468-projection-engine-column lhs-eval-zx nth unsigned-byte-p))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,pause-window
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-pause-window n k envs outs)
                    (fq468-projection-engine-pause-window n k ,engine ,view outs)))
         :hints (("Goal" :induct (fq468-projection-native-pause-window n k envs (fq468-outputs envs initst))
                  :in-theory (disable fq468-outputs fq468-projection-engine-pause-clock
                                      fq468-projection-native-engine-pause-inputs))
                 ("Subgoal *1/2" :use ((:instance ,pause (k (+ k (* 2 (1- n))))))))
         :rule-classes nil)
       (defthm ,drain-window
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-drain-window n k envs outs)
                    (fq468-projection-engine-drain-window n k ,engine ,view outs)))
         :hints (("Goal" :induct (fq468-projection-native-drain-window n k envs (fq468-outputs envs initst))
                  :in-theory (disable fq468-outputs fq468-projection-engine-drain-clock fq468-projection-native-drain-inputs))
                 ("Subgoal *1/2" :use ((:instance ,drain (k (+ k (* 2 (1- n))))))))
         :rule-classes nil))))

(fq468-prove-native-engine-contacts 0)
(fq468-prove-native-engine-contacts 1)
(fq468-prove-native-engine-contacts 2)
(fq468-prove-native-engine-contacts 3)
