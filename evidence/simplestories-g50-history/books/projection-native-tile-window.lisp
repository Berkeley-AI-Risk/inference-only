(in-package "SV")

(include-book "projection-native-tile-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-product-trace" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-native-tile-clock-inputs (contacts contact-constraints product-constraints k envs outs)
  (and (fq468-projection-native-tile-state-clock contacts contact-constraints k envs outs)
       (if (equal (fq468-projection-tile-pin 'op-valid-seen contacts k outs) 1)
           (and (fq468-clock product-constraints k envs outs)
                (unsigned-byte-p 16 (fq468-projection-tile-pin 'saved-act-seen contacts k outs))
                (unsigned-byte-p 10 (fq468-projection-tile-pin 'saved-w-seen contacts k outs)))
         (fq468-projection-low-rise-low-inputs k envs))))

(defun fq468-projection-native-tile-window (n k contacts contact-constraints product-constraints envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-tile-window (1- n) k contacts contact-constraints product-constraints envs outs)
         (fq468-projection-native-tile-clock-inputs contacts contact-constraints product-constraints
                                                    (+ k (* 2 (1- n))) envs outs))))

(local (defthm fq468-projection-tile-product-sign-extension
  (and (equal (logext 27 (logext 10 weight)) (logext 10 weight))
       (equal (logext 18 (logext 16 activation)) (logext 16 activation))
       (equal (logext 26 (loghead 26 product)) (logext 26 product)))
  :hints (("Goal" :in-theory (enable acl2::logext-identity acl2::signed-byte-p-logext
                                    bitops::cancel-loghead-under-logext)))))

(defmacro fq468-prove-projection-native-tile-window (tile)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (product-stem (concatenate 'string "FQ468-G50-PROJECTION-PRODUCT-TILE-" suffix "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-CONSTRAINTS") 'fq468))
         (product-constraints (intern-in-package-of-symbol
                               (concatenate 'string product-stem "PORTS-FSM-CONSTRAINTS") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-TAGS-AND-OPERANDS-COMPLETE-THE-TILE-STATE-STEP") 'fq468))
         (capture (intern-in-package-of-symbol (concatenate 'string product-stem "REACHES-THE-ACCUMULATOR") 'fq468))
         (idle (intern-in-package-of-symbol (concatenate 'string stem "SAMPLED-IDLE-CLOCK-PRESERVES-THE-PRODUCT-PIN") 'fq468))
         (product (intern-in-package-of-symbol (concatenate 'string stem "NATIVE-PRODUCT-MATCHES-THE-STATE-STEP") 'fq468))
         (clock (intern-in-package-of-symbol (concatenate 'string stem "QUALIFIED-NATIVE-CLOCK-IMPLEMENTS-THE-TILE-STEP") 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string stem "PHYSICAL-CLOCK-WINDOW-IMPLEMENTS-THE-TILE-HISTORY") 'fq468))
         (view `(fq468-projection-native-row-view (,contacts) (,bank))))
    `(progn
       (local (defthm ,product
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-tile-clock-inputs
                     (,contacts) (,constraints) (,product-constraints) k envs outs)
                    (fq468-projection-native-product-step-matches ,view k outs)))
         :hints (("Goal"
                  :use (,capture ,idle)
                  :in-theory (e/d (fq468-projection-native-tile-clock-inputs fq468-projection-native-tile-state-clock
                                    fq468-projection-native-product-step-matches fq468-projection-tile-state
                                    fq468-projection-native-row-view fq468-projection-tile-pin
                                    ftl-field-functions ftl-mk-st
                                    ftl-next-pq ftl-mul unsigned-byte-p integer-range-p)
                                  (fq468-clock fq468-outputs fq468-projection-low-rise-low-inputs
                                   loghead logext fsm-eval lhs-eval-zx))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,clock
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-tile-clock-inputs (,contacts) (,constraints) (,product-constraints) k envs outs)
                    (fq468-projection-tile-clock ,view k outs)))
         :hints (("Goal" :use (,product ,step)
                  :in-theory (e/d (fq468-projection-native-tile-clock-inputs)
                                  (fq468-outputs fq468-projection-native-tile-state-clock
                                   fq468-projection-native-product-step-matches fq468-projection-tile-clock))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,history
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-tile-window n k (,contacts) (,constraints) (,product-constraints) envs outs)
                    (fq468-projection-tile-window n k ,view outs)))
         :hints (("Goal" :induct (fq468-projection-native-tile-window
                                  n k (,contacts) (,constraints) (,product-constraints) envs (fq468-outputs envs initst))
                  :in-theory (disable fq468-outputs fq468-projection-native-tile-clock-inputs fq468-projection-tile-clock))
                 ("Subgoal *1/2" :use ((:instance ,clock (k (+ k (* 2 (1- n))))))))
         :rule-classes nil))))

(fq468-prove-projection-native-tile-window 0)
(fq468-prove-projection-native-tile-window 1)
(fq468-prove-projection-native-tile-window 2)
(fq468-prove-projection-native-tile-window 3)
