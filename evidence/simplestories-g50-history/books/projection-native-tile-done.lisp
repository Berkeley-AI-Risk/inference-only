(in-package "SV")

(include-book "projection-native-tile-window" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-terminal-drain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-native-done-view (contacts bank)
  (cons (cons 'done (cdr (hons-get 'next-done contacts)))
        (fq468-projection-native-row-view contacts bank)))

(defthm fq468-projection-adding-native-done-preserves-the-tile-clock-view
  (let ((row (fq468-projection-native-row-view contacts bank))
        (done (fq468-projection-native-done-view contacts bank)))
    (and (equal (fq468-projection-tile-input done k outs) (fq468-projection-tile-input row k outs))
         (equal (fq468-projection-tile-state done k outs) (fq468-projection-tile-state row k outs))
         (equal (fq468-projection-tile-clock done k outs) (fq468-projection-tile-clock row k outs))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-native-done-view fq468-projection-tile-input
                                    fq468-projection-tile-state fq468-projection-tile-clock fq468-projection-tile-pin)
                                   (fq468-projection-native-row-view fq468-projection-tile-project
                                    ftl-mk-st ftl-mk-in ftl-next lhs-eval-zx nth logext)))))

(defthm fq468-projection-adding-native-done-preserves-the-tile-history
  (let ((row (fq468-projection-native-row-view contacts bank))
        (done (fq468-projection-native-done-view contacts bank)))
    (and (equal (fq468-projection-tile-window n k done outs) (fq468-projection-tile-window n k row outs))
         (equal (fq468-projection-tile-no-earlier-terminal n k done outs)
                (fq468-projection-tile-no-earlier-terminal n k row outs))))
  :hints (("Goal" :induct (fq468-projection-tile-window n k (fq468-projection-native-done-view contacts bank) outs)
           :in-theory (e/d (fq468-projection-tile-no-earlier-terminal)
                           (fq468-projection-tile-clock fq468-projection-tile-input ftl-accept ftl-last)))))

(defund fq468-projection-native-done-inputs (contacts constraints k envs outs)
  (and (fq468-clock constraints k envs outs)
       (equal (fq468-projection-tile-pin 'rst-low-seen contacts k outs) 1)
       (equal (fq468-projection-tile-pin 'rst-rise-seen contacts (+ 1 k) outs) 1)
       (equal (fq468-projection-tile-pin 'rst-after-seen contacts (+ 2 k) outs) 1)
       (unsigned-byte-p 1 (fq468-projection-tile-pin 'kill-seen contacts k outs))
       (unsigned-byte-p 1 (fq468-projection-tile-pin 'begin-seen contacts k outs))
       (unsigned-byte-p 1 (fq468-projection-tile-pin 'product-valid-seen contacts k outs))
       (unsigned-byte-p 1 (fq468-projection-tile-pin 'product-last-seen contacts k outs))
       (unsigned-byte-p 4 (fq468-projection-tile-pin 'product-row-seen contacts k outs))))

(defun fq468-projection-native-done-window (n k contacts constraints envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-done-window (1- n) k contacts constraints envs outs)
         (fq468-projection-native-done-inputs contacts constraints (+ k (* 2 (1- n))) envs outs))))

(defmacro fq468-prove-native-tile-done (tile)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-CONSTRAINTS") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string stem "PULSES-DONE-ON-THE-TERMINAL-ROW") 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string stem "NATIVE-DONE-CONTROLS-SHARE-THE-ROW-VIEW-PINS") 'fq468))
         (clock (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-CLOCK-ESTABLISHES-THE-DONE-EQUATION") 'fq468))
         (window (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-CLOCKS-SUPPLY-THE-DONE-WINDOW") 'fq468))
         (view `(fq468-projection-native-done-view (,contacts) (,bank))))
    `(progn
       (local (defthm ,alias
         (let ((view (fq468-projection-native-row-view (,contacts) (,bank)))
               (contacts (,contacts)))
           (and (equal (cadr (hons-get 'kill view)) (cadr (hons-get 'kill-seen contacts)))
                (equal (cadr (hons-get 'begin view)) (cadr (hons-get 'begin-seen contacts)))
                (equal (cadr (hons-get 'product-valid view)) (cadr (hons-get 'product-valid-seen contacts)))
                (equal (cadr (hons-get 'product-last view)) (cadr (hons-get 'product-last-seen contacts)))
                (equal (cadr (hons-get 'product-row view)) (cadr (hons-get 'product-row-seen contacts)))))
         :hints (("Goal" :in-theory (enable fq468-projection-native-row-view ,bank ,contacts)))
         :rule-classes nil))
       (defthm ,clock
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-done-inputs (,contacts) (,constraints) k envs outs)
                    (fq468-projection-tile-done-clock ,view k outs)))
         :hints (("Goal"
                  :use (,alias (:instance ,edge (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                  :in-theory (e/d (fq468-projection-native-done-inputs fq468-projection-tile-done-clock
                                    fq468-projection-tile-done fq468-projection-native-done-view
                                    fq468-projection-tile-input fq468-projection-tile-state fq468-projection-tile-pin
                                    fq468-clock fq468-outputs ftl-field-functions ftl-mk-in ftl-mk-st)
                                   (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take logext ftl-next-done
                                    svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,window
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-done-window n k (,contacts) (,constraints) envs outs)
                    (fq468-projection-tile-done-window n k ,view outs)))
         :hints (("Goal" :induct (fq468-projection-native-done-window
                                  n k (,contacts) (,constraints) envs (fq468-outputs envs initst))
                  :in-theory (disable fq468-outputs fq468-projection-native-done-inputs fq468-projection-tile-done-clock))
                 ("Subgoal *1/2" :use ((:instance ,clock (k (+ k (* 2 (1- n))))))))
         :rule-classes nil))))

(fq468-prove-native-tile-done 0)
(fq468-prove-native-tile-done 1)
(fq468-prove-native-tile-done 2)
(fq468-prove-native-tile-done 3)
