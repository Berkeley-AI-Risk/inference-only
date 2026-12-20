(in-package "SV")

(include-book "projection-native-product-idle-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "centaur/sv/svex/rsh-concat" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund fq468-projection-low-rise-low-inputs (k envs)
  (and (natp k) (<= (+ 3 k) (len envs))
       (equal (svex-env-lookup "core_clk_i" (nth k envs)) 0)
       (equal (svex-env-lookup "core_clk_i" (nth (+ 1 k) envs)) 1)
       (equal (svex-env-lookup "core_clk_i" (nth (+ 2 k) envs)) 0)
       (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))))

(defund fq468-projection-state-before-sample (k envs initst)
  (fsm-final-state (take k envs) initst (fsm->nextstate (g50-candidate-board-fsm))))

(local (defthm fq468-projection-replay-continues-from-the-prefix-state
  (implies (and (natp k) (<= k (len envs)))
           (equal (nthcdr k (fq468-outputs envs initst))
                  (fsm-eval (nthcdr k envs)
                            (fq468-projection-state-before-sample k envs initst)
                            (g50-candidate-board-fsm))))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-state-before-sample fq468-outputs
                            nthcdr-of-fsm-eval-is-fsm-eval svex-unroll-state-is-fsm-final-state)
                           (fsm-eval fsm-final-state g50-candidate-board-fsm))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-take-three-samples
  (equal (take 3 samples) (list (nth 0 samples) (nth 1 samples) (nth 2 samples)))
  :hints (("Goal" :in-theory (enable take nth)))
  :rule-classes nil))

(local (defthm fq468-projection-fsm-emits-three-consecutive-outputs
  (let* ((nextstate (fsm->nextstate fsm))
         (state-1 (fsm-step (nth 0 inputs) state nextstate))
         (state-2 (fsm-step (nth 1 inputs) state-1 nextstate)))
    (implies (<= 3 (len inputs))
             (equal (take 3 (fsm-eval inputs state fsm))
                    (list (fsm-step-outs (nth 0 inputs) state fsm)
                          (fsm-step-outs (nth 1 inputs) state-1 fsm)
                          (fsm-step-outs (nth 2 inputs) state-2 fsm)))))
  :hints (("Goal" :in-theory (e/d (take nth)
                                  (fsm-eval fsm-step fsm-step-outs))))
  :rule-classes nil))

(local (defthm fq468-projection-low-rise-low-is-a-consecutive-replay
  (let* ((fsm (g50-candidate-board-fsm))
         (nextstate (fsm->nextstate fsm))
         (state (fq468-projection-state-before-sample k envs initst))
         (low (nth k envs))
         (rise (nth (+ 1 k) envs))
         (after (nth (+ 2 k) envs))
         (rise-state (fsm-step low state nextstate))
         (after-state (fsm-step rise rise-state nextstate))
         (outs (fq468-outputs envs initst)))
    (implies (and (natp k) (<= (+ 3 k) (len envs)))
             (and (equal (nth k outs) (fsm-step-outs low state fsm))
                  (equal (nth (+ 1 k) outs) (fsm-step-outs rise rise-state fsm))
                  (equal (nth (+ 2 k) outs) (fsm-step-outs after after-state fsm)))))
  :hints (("Goal"
           :use (fq468-projection-replay-continues-from-the-prefix-state
                 (:instance fq468-projection-take-three-samples
                            (samples (nthcdr k (fq468-outputs envs initst))))
                 (:instance fq468-projection-fsm-emits-three-consecutive-outputs
                            (inputs (nthcdr k envs)) (fsm (g50-candidate-board-fsm))
                            (state (fq468-projection-state-before-sample k envs initst))))
           :in-theory (e/d (acl2::nth-of-nthcdr acl2::len-of-nthcdr)
                           (fsm-eval fsm-step-outs fsm-step g50-candidate-board-fsm fsm-final-state
                            fq468-projection-state-before-sample
                            nthcdr-of-fsm-eval-is-fsm-eval))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-fsm-state-keys-leave-clock-and-overrides-as-inputs
  (let ((keys (svex-alist-keys (fsm->nextstate (g50-candidate-board-fsm)))))
    (and (not (member "core_clk_i" keys))
         (svarlist-nonoverride-p keys :test)))
  :hints (("Goal" :in-theory (enable (:e g50-candidate-board-fsm) (:e fsm->nextstate)
                                     (:e svex-alist-keys) (:e svarlist-nonoverride-p))))
  :rule-classes nil))

(local (defthm fq468-projection-fsm-extract-binds-only-the-state-keys
  (iff (svex-env-boundp key (svex-env-extract keys env))
       (member (svar-fix key) (svarlist-fix keys)))
  :hints (("Goal" :in-theory (enable svex-env-extract svarlist-fix svex-env-boundp)))))

(local (defthm fq468-projection-nonoverride-state-excludes-every-override
  (implies (and (svarlist-nonoverride-p keys :test)
                (svar-override-p key :test))
           (not (member (svar-fix key) (svarlist-fix keys))))
  :hints (("Goal" :induct (len keys)
           :in-theory (enable svarlist-nonoverride-p svarlist-fix)))))

(local (defthm fq468-projection-fsm-clock-and-tests-use-the-input
  (implies (or (equal key "core_clk_i") (svar-override-p key :test))
           (equal (svex-env-lookup key (fsm-step-env input state-env (fsm->nextstate (g50-candidate-board-fsm))))
                  (svex-env-lookup key input)))
  :hints (("Goal"
           :use (fq468-projection-fsm-state-keys-leave-clock-and-overrides-as-inputs
                 (:instance fq468-projection-nonoverride-state-excludes-every-override
                            (keys (svex-alist-keys (fsm->nextstate (g50-candidate-board-fsm))))))
           :in-theory (e/d (fsm-step-env)
                           (svex-env-extract svex-env-lookup svex-env-boundp
                            g50-candidate-board-fsm (:e g50-candidate-board-fsm)
                            member-svex-alist-keys))
           :do-not-induct t))))

(local (defthm fq468-projection-unforced-sample-has-no-set-test-bit
  (implies (and (svar-override-p key :test) (svex-envs-ovtestsimilar input nil))
           (equal (4vec-1mask (svex-env-lookup key input)) 0))
  :hints (("Goal"
           :use ((:instance svex-envs-ovtestsimilar-necc (x input) (y nil) (k key)))
           :in-theory (e/d (4vec-1mask-equiv)
                           (svex-envs-ovtestsimilar (:equivalence svex-envs-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))))

(local (defthm fq468-projection-three-input-samples-have-no-overrides
  (implies (fq468-projection-low-rise-low-inputs k envs)
           (and (svex-envs-ovtestsimilar (nth k envs) nil)
                (svex-envs-ovtestsimilar (nth (+ 1 k) envs) nil)
                (svex-envs-ovtestsimilar (nth (+ 2 k) envs) nil)))
  :hints (("Goal"
           :use ((:instance svex-envs-ovtestsimilar-nth-when-svex-envlists-ovtestsimilar
                            (n 0) (x (take 3 (nthcdr k envs))) (y '(nil nil nil)))
                 (:instance svex-envs-ovtestsimilar-nth-when-svex-envlists-ovtestsimilar
                            (n 1) (x (take 3 (nthcdr k envs))) (y '(nil nil nil)))
                 (:instance svex-envs-ovtestsimilar-nth-when-svex-envlists-ovtestsimilar
                            (n 2) (x (take 3 (nthcdr k envs))) (y '(nil nil nil))))
           :in-theory (e/d (fq468-projection-low-rise-low-inputs acl2::nth-of-nthcdr)
                           (svex-envlists-ovtestsimilar svex-envs-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            (:equivalence svex-envs-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defmacro fq468-prove-projection-native-idle-trace (tile)
  (let* ((suffix (str::natstr tile))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string stem "PRODUCT-TRACE-PROBE-ALIAS") 'fq468))
         (idle (intern-in-package-of-symbol (concatenate 'string stem "IDLE-CLOCK-PRESERVES-THE-PHYSICAL-PRODUCT") 'fq468))
         (result (intern-in-package-of-symbol (concatenate 'string stem "SAMPLED-IDLE-CLOCK-PRESERVES-THE-PRODUCT-PIN") 'fq468)))
    `(progn
       (local (defthm ,alias
         (and (equal (fq468-projection-tile-pin 'product-seen (,bank) k outs)
                     (4vec-concat 26 (svex-env-lookup (fq468-projection-product-svar ,tile "product_q" 0) (nth k outs)) 0))
              (equal (fq468-projection-tile-pin 'op-valid-seen (,contacts) k outs)
                     (4vec-concat 1 (svex-env-lookup (fq468-projection-product-svar ,tile "op_valid_q" 0) (nth k outs)) 0)))
         :hints (("Goal"
                  :in-theory (e/d (fq468-projection-tile-pin fq468-projection-product-svar
                                   lhs-eval-zx lhatom-eval-zero ,contacts ,bank)
                                  (svex-env-lookup 4vec-concat nth))))))
       (defthm ,result
         (let ((outs (fq468-outputs envs initst)))
           (implies (and (fq468-projection-low-rise-low-inputs k envs)
                         (equal (fq468-projection-tile-pin 'op-valid-seen (,contacts) k outs) 0))
                    (equal (fq468-projection-tile-pin 'product-seen (,bank) (+ 2 k) outs)
                           (fq468-projection-tile-pin 'product-seen (,bank) k outs))))
         :hints (("Goal"
                  :use (fq468-projection-low-rise-low-is-a-consecutive-replay
                        fq468-projection-three-input-samples-have-no-overrides
                        (:instance ,alias (outs (fq468-outputs envs initst)))
                        (:instance ,alias (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                        (:instance ,idle (low (nth k envs)) (rise (nth (+ 1 k) envs)) (after (nth (+ 2 k) envs))
                                   (initial (fq468-projection-state-before-sample k envs initst))))
                  :in-theory (e/d (fq468-projection-low-rise-low-inputs)
                                  (fq468-outputs fsm-eval fsm-step-outs fsm-step fsm-step-env
                                   g50-candidate-board-fsm fsm->nextstate svex-env-lookup 4vec-concat
                                   fq468-projection-state-before-sample fq468-projection-product-svar ,alias
                                   svex-envlists-ovtestsimilar svex-envs-ovtestsimilar
                                   (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                                   (:equivalence svex-envs-ovtestsimilar-is-an-equivalence)))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-projection-native-idle-trace 0)
(fq468-prove-projection-native-idle-trace 1)
(fq468-prove-projection-native-idle-trace 2)
(fq468-prove-projection-native-idle-trace 3)
