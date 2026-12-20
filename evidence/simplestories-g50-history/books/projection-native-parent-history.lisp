(in-package "SV")

(include-book "projection-native-row-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-head-ranked-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-engine-calendar-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-native-parent-clock (contacts constraints k envs outs)
  (implies (equal (fq468-projection-tile-pin 'accept-seen contacts k outs) 1)
           (and (fq468-clock constraints k envs outs)
                (unsigned-byte-p 1 (fq468-projection-tile-pin 'pwv-seen contacts k outs))
                (unsigned-byte-p 3 (fq468-projection-tile-pin 'ads-seen contacts k outs))
                (unsigned-byte-p 1 (fq468-projection-tile-pin 'ewr-seen contacts k outs))
                (unsigned-byte-p 1 (fq468-projection-tile-pin 'locked-seen contacts k outs))
                (unsigned-byte-p 1 (fq468-projection-tile-pin 'uf-seen contacts k outs))
                (unsigned-byte-p 1 (fq468-projection-tile-pin 'fail-seen contacts k outs))
                (unsigned-byte-p 1 (fq468-projection-tile-pin 'clear-seen contacts k outs))
                (integerp (fq468-projection-tile-pin 'weight-word-seen
                           (fq468-g50-head-ranked-parent-view) k outs)))))

(defun fq468-projection-native-parent-window (n contacts constraints k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-parent-window (1- n) contacts constraints k envs outs)
         (fq468-projection-native-parent-clock contacts constraints (+ k (* 2 (1- n))) envs outs))))

(local
 (defthm fq468-projection-wire-stripe-slice
   (implies (and (integerp stripe) (natp offset))
            (equal (4vec-concat 160 (4vec-rsh offset stripe) 0)
                   (loghead 160 (logtail offset stripe))))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec-rsh 4vec-shift-core
                                     4vec 4vec->upper 4vec->lower
                                     2vec 2vec-p 2vec->val logtail
                                     bitops::expt-2-is-ash)))))

(local
 (defthm fq468-projection-lhs-stripe-slice
   (implies (and (integerp (lhs-eval-zx stripe env)) (natp offset))
            (equal (lhs-eval-zx (lhs-concat 160 (lhs-rsh offset stripe) nil) env)
                   (loghead 160 (logtail offset (lhs-eval-zx stripe env)))))
   :hints (("Goal" :in-theory (e/d (2vec 4vec) (lhs-eval-zx lhs-concat lhs-rsh loghead logtail))))
   :rule-classes nil))

(defmacro fq468-prove-projection-native-parent-history (tile)
  (let* ((index (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" index "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-CONSTRAINTS") 'fq468))
         (admission (intern-in-package-of-symbol (concatenate 'string stem "ADMISSION-FOLLOWS-THE-PARENT-WEIGHT-TRANSFER") 'fq468))
         (ports (intern-in-package-of-symbol (concatenate 'string stem "ACTIVATION-AND-WEIGHT-INPUTS-ARE-THE-PARENT-PORTS") 'fq468))
         (aliases (intern-in-package-of-symbol (concatenate 'string stem "NATIVE-PARENT-ALIASES") 'fq468))
         (clock (intern-in-package-of-symbol (concatenate 'string stem "SAMPLES-THE-RANKED-PARENT-OPERANDS") 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string stem "NATIVE-CLOCKS-ESTABLISH-THE-PARENT-OPERAND-WINDOW") 'fq468))
         (bank (intern-in-package-of-symbol
                (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" index "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (view `(fq468-projection-native-row-view (,contacts) (,bank))))
    `(progn
       (local (defthm ,aliases
         (let ((parent (fq468-g50-head-ranked-parent-view))
               (contact (,contacts))
               (engine (fq468-projection-engine-calendar-ports-fsm-output-map)))
           (and (equal (cadr (hons-get 'saved-word-seen parent)) (cadr (hons-get 'pac-seen contact)))
                (equal (cadr (hons-get 'weight-word-seen parent)) (cadr (hons-get 'pws-seen contact)))
                (equal (cadr (hons-get 'weight-take parent)) (cadr (hons-get 'parent-take contact)))
                (equal (cadr (hons-get 'accept-seen contact)) (cadr (hons-get 'fire-seen engine)))))
         :hints (("Goal" :in-theory (enable fq468-g50-head-ranked-parent-view
                                            fq468-projection-activation-ports-fsm-output-map
                                            fq468-projection-engine-calendar-ports-fsm-output-map ,contacts)))
         :rule-classes nil))
       (defthm ,clock
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-parent-clock (,contacts) (,constraints) k envs outs)
                    (fq468-projection-tile-parent-port ,tile ,view (fq468-g50-head-ranked-parent-view) k outs)))
         :hints (("Goal"
                  :use (,aliases ,ports (:instance ,admission (base-cycle k))
                        (:instance fq468-projection-lhs-stripe-slice
                                   (offset ,(* 160 tile))
                                   (stripe (cadr (hons-get 'pws-seen (,contacts))))
                                   (env (nth k (fq468-outputs envs initst)))))
                  :in-theory (e/d (fq468-projection-native-parent-clock fq468-projection-tile-parent-port
                                   fq468-projection-tile-input fq468-projection-native-row-view
                                   fq468-projection-tile-pin fq468-clock fq468-outputs
                                   ftl-mk-in ftl-field-functions)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   loghead logtail logext
                                   svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,history
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-parent-window n (,contacts) (,constraints) k envs outs)
                    (fq468-projection-tile-parent-window n k ,tile ,view (fq468-g50-head-ranked-parent-view) outs)))
         :hints (("Goal" :induct (fq468-projection-native-parent-window
                                  n (,contacts) (,constraints) k envs (fq468-outputs envs initst)))
                 ("Subgoal *1/2" :use ((:instance ,clock (k (+ k (* 2 (1- n))))))))
         :rule-classes nil))))

(fq468-prove-projection-native-parent-history 0)
(fq468-prove-projection-native-parent-history 1)
(fq468-prove-projection-native-parent-history 2)
(fq468-prove-projection-native-parent-history 3)
