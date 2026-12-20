(in-package "SV")

(include-book "projection-native-row-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-first-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-native-tile-state-clock (contacts constraints k envs outs)
  (let ((kill (fq468-projection-tile-pin 'kill-seen contacts k outs))
        (begin (fq468-projection-tile-pin 'begin-seen contacts k outs))
        (accept (fq468-projection-tile-pin 'accept-seen contacts k outs)))
    (and (fq468-clock constraints k envs outs)
         (equal (fq468-projection-tile-pin 'rst-low-seen contacts k outs) 1)
         (equal (fq468-projection-tile-pin 'rst-rise-seen contacts (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'rst-after-seen contacts (+ 2 k) outs) 1)
         (unsigned-byte-p 1 kill) (unsigned-byte-p 1 begin) (unsigned-byte-p 1 accept)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'first-seen contacts k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'last-seen contacts k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'busy-seen contacts k outs))
         (unsigned-byte-p 4 (fq468-projection-tile-pin 'slice-seen contacts k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'beat-first-seen contacts k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'beat-last-seen contacts k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'op-valid-seen contacts k outs))
         (unsigned-byte-p 4 (fq468-projection-tile-pin 'op-row-seen contacts k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'op-first-seen contacts k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'op-last-seen contacts k outs))
         (unsigned-byte-p 16 (fq468-projection-tile-pin 'activation-seen contacts k outs))
         (unsigned-byte-p 160 (fq468-projection-tile-pin 'weights-seen contacts k outs))
         (or (and (equal kill 0) (equal begin 0) (equal accept 1))
             (and (unsigned-byte-p 150 (fq468-projection-tile-pin 'tail-seen contacts k outs))
                  (unsigned-byte-p 16 (fq468-projection-tile-pin 'saved-act-seen contacts k outs))
                  (unsigned-byte-p 10 (fq468-projection-tile-pin 'saved-w-seen contacts k outs)))))))

(defund fq468-projection-native-product-step-matches (map k outs)
  (let ((s (fq468-projection-tile-state map k outs)))
    (equal (ftl-pq (fq468-projection-tile-state map (+ 2 k) outs))
           (ftl-next-pq (ftl-opv s) (ftl-mul (ftl-wq s) (ftl-act s)) (ftl-pq s)))))

(local (defthm fq468-projection-tile-weight-decodes-its-wire
  (equal (logext 10 (loghead 10 weight)) (logext 10 weight))
  :hints (("Goal" :in-theory (enable bitops::cancel-loghead-under-logext)))))

(local (in-theory (disable ftl-next-functions)))

(defmacro fq468-prove-native-tile-state (tile)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-CONSTRAINTS") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (tags (intern-in-package-of-symbol (concatenate 'string stem "ADVANCES-THE-ISSUE-AND-PRODUCT-TAGS") 'fq468))
         (reset (intern-in-package-of-symbol (concatenate 'string stem "RESET-EMPTY-PIPELINE") 'fq468))
         (operands (intern-in-package-of-symbol (concatenate 'string stem "ADVANCES-THE-RETAINED-OPERANDS") 'fq468))
         (first (intern-in-package-of-symbol (concatenate 'string stem "ACCEPTED-COLUMN-INITIALIZES-THE-OPERANDS") 'fq468))
         (empty (intern-in-package-of-symbol (concatenate 'string stem "RESET-ESTABLISHES-THE-EMPTY-TILE-STATE") 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-TAGS-AND-OPERANDS-COMPLETE-THE-TILE-STATE-STEP") 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string stem "STATE-CLOCK-PINS-ALIAS") 'fq468))
         (view `(fq468-projection-native-row-view (,contacts) (,bank))))
    `(progn
       (local (defthm ,alias
         (let ((map ,view) (contacts (,contacts)))
           (and (equal (cadr (hons-get 'reset-n map)) (cadr (hons-get 'rst-rise-seen contacts)))
                (equal (cadr (hons-get 'reset-n map)) (cadr (hons-get 'rst-after-seen contacts)))
                (equal (cadr (hons-get 'kill map)) (cadr (hons-get 'kill-seen contacts)))
                (equal (cadr (hons-get 'begin map)) (cadr (hons-get 'begin-seen contacts)))
                (equal (cadr (hons-get 'product-valid map)) (cadr (hons-get 'next-product-valid contacts)))
                (equal (cadr (hons-get 'product-row map)) (cadr (hons-get 'next-product-row contacts)))
                (equal (cadr (hons-get 'product-first map)) (cadr (hons-get 'next-product-first contacts)))))
         :hints (("Goal" :in-theory (enable fq468-projection-native-row-view ,bank ,contacts)))
         :rule-classes nil))
       (defthm ,empty
         (let ((outs (fq468-outputs envs initst)))
           (implies (and (fq468-clock (,constraints) k envs outs)
                         (equal (fq468-projection-tile-pin 'rst-low-seen (,contacts) k outs) 0)
                         (equal (fq468-projection-tile-pin 'rst-rise-seen (,contacts) (+ 1 k) outs) 0)
                         (equal (fq468-projection-tile-pin 'rst-after-seen (,contacts) (+ 2 k) outs) 0))
                    (pe-empty (fq468-projection-tile-state ,view (+ 2 k) outs))))
         :hints (("Goal"
                  :use (,alias (:instance ,reset (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
                  :in-theory (e/d (pe-empty fq468-projection-tile-state fq468-projection-tile-pin
                                    fq468-projection-native-row-view fq468-clock fq468-outputs ftl-field-functions)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                                   logext loghead))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,step
         (let ((outs (fq468-outputs envs initst)))
           (implies (and (fq468-projection-native-tile-state-clock (,contacts) (,constraints) k envs outs)
                         (fq468-projection-native-product-step-matches ,view k outs))
                    (fq468-projection-tile-clock ,view k outs)))
         :hints (("Goal"
                  :use (,alias
                        (:instance ,tags (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                        (:instance ,operands (base-cycle k) (base-cycle+2 (+ 2 k)))
                        (:instance ,first (base-cycle k) (base-cycle+2 (+ 2 k))))
                  :in-theory (e/d (fq468-projection-native-tile-state-clock
                                    fq468-projection-native-product-step-matches
                                    fq468-projection-tile-clock fq468-projection-tile-state
                                    fq468-projection-tile-input fq468-projection-tile-project
                                    fq468-projection-native-row-view fq468-projection-tile-pin
                                    fq468-clock fq468-outputs ftl-next ftl-field-functions
                                    ftl-mk-st ftl-mk-in ftl-issue ftl-clr ftl-next-act ftl-next-wq ftl-next-tail)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                                   ftl-mul logext loghead logtail))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-native-tile-state 0)
(fq468-prove-native-tile-state 1)
(fq468-prove-native-tile-state 2)
(fq468-prove-native-tile-state 3)
