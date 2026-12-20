(in-package "SV")

(include-book "projection-native-idle-product" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-sampled-latch-form (signal width output-expression)
  (list 'concat width
        (list 'bit?! (svar-change-override signal :test)
              (svar-change-override signal :val) output-expression)
        0))

(local
 (defthm fq468-projection-latch-svex-call-value
   (implies (and (symbolp fn) fn (not (member-eq fn '(quote :var t))))
            (equal (svex-eval (cons fn args) env)
                   (svex-apply fn (svexlist-eval args env))))
   :hints (("Goal" :expand ((svex-eval (cons fn args) env))
            :in-theory (enable svex-kind svex-call->fn svex-call->args fnsym-fix)))))

(local
 (defthm fq468-projection-latch-svex-variable-value
   (implies (svar-p key)
            (equal (svex-eval key env) (svex-env-lookup key env)))
   :hints (("Goal" :expand ((svex-eval key env))
            :in-theory (enable svex-kind svex-var->name svar-p)))))

(local
 (defthm fq468-projection-latch-svex-width-is-a-constant
   (implies (natp width)
            (equal (svex-eval width env) width))
   :hints (("Goal" :expand ((svex-eval width env))
            :in-theory (enable svex-kind svex-quote->val 4vec-fix 4vec-p)))))

(local
 (defthm fq468-projection-latch-without-override-samples-the-output
   (implies (and (natp width)
                 (equal (4vec-1mask (svex-env-lookup (svar-change-override signal :test) env)) 0))
            (equal (svex-eval (fq468-projection-sampled-latch-form signal width expr) env)
                   (4vec-concat width (svex-eval expr env) 0)))
   :hints (("Goal" :in-theory (e/d (fq468-projection-sampled-latch-form
                                    svexlist-eval svex-apply svex-eval-of-quoted 4vec-bit?! 4vec-bitmux logite)
                                   (svex-env-lookup 4vec-concat 4vec-1mask svar-change-override))
            :do-not-induct t))
   :rule-classes nil))

(local (defthm fq468-g50-projection-compiled-clock-latch
  (equal (svex-lookup (make-svar :name "core_clk_i" :delay 1)
                      (fsm->nextstate (g50-candidate-board-fsm)))
         '(concat 1 "core_clk_i" 0))
  :hints (("Goal" :in-theory (enable (:e g50-candidate-board-fsm)
                                     (:e fsm->nextstate) (:e svex-lookup))))
  :rule-classes nil))

(defthm fq468-g50-projection-fsm-saves-the-clock-input
  (let* ((next (fsm->nextstate (g50-candidate-board-fsm)))
         (env (fsm-step-env input state-env next)))
    (equal (svex-env-lookup (make-svar :name "core_clk_i" :delay 1) (fsm-step input state-env next))
           (4vec-concat 1 (svex-env-lookup "core_clk_i" env) 0)))
  :hints (("Goal"
           :use fq468-g50-projection-compiled-clock-latch
           :in-theory (e/d (fsm-step svexlist-eval svex-apply svex-eval-of-quoted)
                           (fsm-step-env svex-alist-eval svex-env-lookup svex-lookup
                            (:e fsm->nextstate) (:e g50-candidate-board-fsm) 4vec-concat))
           :do-not-induct t))
  :rule-classes nil)

(defmacro fq468-prove-projection-native-product-latches (tile)
  (let* ((name (concatenate 'string "FQ468-G50-PROJECTION-TILE-" (str::natstr tile) "-"))
         (compiled (intern-in-package-of-symbol (concatenate 'string name "COMPILED-PRODUCT-LATCHES") 'fq468))
         (samples (intern-in-package-of-symbol (concatenate 'string name "LATCHES-PRODUCT-AND-VALID-OUTPUTS") 'fq468))
         (valid `(fq468-projection-product-svar ,tile "op_valid_q" 0))
         (product `(fq468-projection-product-svar ,tile "product_q" 0))
         (product-state `(fq468-projection-product-svar ,tile "product_q" 1))
         (valid-state `(fq468-projection-product-svar ,tile "op_valid_q" 1))
         (fsm '(g50-candidate-board-fsm))
         (step-env `(fsm-step-env input state-env (fsm->nextstate ,fsm))))
    `(progn
       (local (defthm ,compiled
         (let ((initial (fsm->nextstate ,fsm)) (values (fsm->values ,fsm)))
           (and (equal (svex-lookup ,product-state initial)
                       (fq468-projection-sampled-latch-form ,product 26 (svex-lookup ,product values)))
                (equal (svex-lookup ,valid-state initial)
                       (fq468-projection-sampled-latch-form ,valid 1 (svex-lookup ,valid values)))))
         :hints (("Goal" :in-theory (enable (:e fq468-projection-product-svar)
                                            (:e fq468-projection-sampled-latch-form)
                                            (:e g50-candidate-board-fsm)
                                            (:e fsm->nextstate) (:e fsm->values) (:e svex-lookup))))
         :rule-classes nil))
       (defthm ,samples
         (let* ((next (fsm->nextstate ,fsm))
                (env ,step-env)
                (state-after (fsm-step input state-env next))
                (outputs (fsm-step-outs input state-env ,fsm)))
           (implies (and (equal (4vec-1mask (svex-env-lookup (svar-change-override ,product :test) env)) 0)
                         (equal (4vec-1mask (svex-env-lookup (svar-change-override ,valid :test) env)) 0))
                    (and (equal (svex-env-lookup ,product-state state-after)
                                (4vec-concat 26 (svex-env-lookup ,product outputs) 0))
                         (equal (svex-env-lookup ,valid-state state-after)
                                (4vec-concat 1 (svex-env-lookup ,valid outputs) 0)))))
         :hints (("Goal"
                  :use (,compiled
                        (:instance fq468-projection-latch-without-override-samples-the-output
                                   (signal ,product) (width 26)
                                   (expr (svex-lookup ,product (fsm->values ,fsm))) (env ,step-env))
                        (:instance fq468-projection-latch-without-override-samples-the-output
                                   (signal ,valid) (width 1)
                                   (expr (svex-lookup ,valid (fsm->values ,fsm))) (env ,step-env)))
                  :in-theory (e/d (fsm-step fsm-step-outs)
                                  (g50-candidate-board-fsm (:e g50-candidate-board-fsm)
                                   fsm-step-env fsm->nextstate fsm->values svex-alist-eval svex-lookup
                                   svex-eval svex-env-lookup 4vec-concat 4vec-1mask
                                   fq468-projection-product-svar svar-change-override))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-projection-native-product-latches 0)
(fq468-prove-projection-native-product-latches 1)
(fq468-prove-projection-native-product-latches 2)
(fq468-prove-projection-native-product-latches 3)
