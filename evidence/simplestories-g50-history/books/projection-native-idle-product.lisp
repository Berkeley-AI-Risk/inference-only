(in-package "SV")

(include-book "projection-native-row-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/sv/svex/rsh-concat" :dir :system))

(defund fq468-projection-product-svar (tile suffix delay)
  (make-svar :name (append '("u_machine" "u_machine" "u_six_layers" "u_datapath"
                            "u_projection" "u_shared_engine" "u_engine" "g_tile")
                          (cons tile (cons "u_tile" suffix)))
             :delay delay))

(defund fq468-projection-product-register-form (tile)
  (let ((previous-clock (make-svar :name "core_clk_i" :delay 1))
        (valid (fq468-projection-product-svar tile "op_valid_q" 1))
        (old (fq468-projection-product-svar tile "product_q" 1))
        (product (fq468-projection-product-svar tile '("g_lane" 0 . "product") 1)))
    (list 'concat 26
          (list '? (list 'bitand (list 'bitnot previous-clock)
                         '(concat 1 "core_clk_i" 0))
                (list '?* (list 'concat 1 valid 0) product old)
                old)
          0)))

(local
 (defthm fq468-projection-product-svar-is-a-variable
   (svar-p (fq468-projection-product-svar tile suffix delay))
   :hints (("Goal" :in-theory (enable fq468-projection-product-svar)))))

(local
 (defthm fq468-projection-product-svex-variable-value
   (implies (svar-p key)
            (equal (svex-eval key env) (svex-env-lookup key env)))
   :hints (("Goal" :expand ((svex-eval key env))
            :in-theory (enable svex-kind svex-var->name svar-p)))))

(local
 (defthm fq468-projection-product-svex-call-value
   (implies (and (symbolp fn) fn (not (member-eq fn '(quote :var t))))
            (equal (svex-eval (cons fn args) env)
                   (svex-apply fn (svexlist-eval args env))))
   :hints (("Goal" :expand ((svex-eval (cons fn args) env))
            :in-theory (enable svex-kind svex-call->fn svex-call->args fnsym-fix)))))

(local
 (defthm fq468-projection-product-mux-chooses-the-held-word
   (and (equal (4vec-? 0 a b) (4vec-fix b))
        (equal (4vec-? 1 a b) (4vec-fix a))
        (equal (4vec-?* 0 a b) (4vec-fix b))
        (equal (4vec-bitand a 0) 0))
   :hints (("Goal" :in-theory (enable 4vec-? 4vec-?* 3vec-? 3vec-?*
                                     4vec-bitand 3vec-bitand 3vec-fix
                                     4vec->upper 4vec->lower 4vec)))))

(local
 (defthm fq468-projection-product-register-form-holds-when-idle
   (implies (or (equal (svex-env-lookup "core_clk_i" env) 0)
                (and (equal (svex-env-lookup "core_clk_i" env) 1)
                     (equal (svex-env-lookup (make-svar :name "core_clk_i" :delay 1) env) 0)
                     (equal (svex-env-lookup (fq468-projection-product-svar tile "op_valid_q" 1) env) 0)))
            (equal (svex-eval (fq468-projection-product-register-form tile) env)
                   (4vec-concat 26 (svex-env-lookup (fq468-projection-product-svar tile "product_q" 1) env) 0)))
   :hints (("Goal"
            :cases ((equal (svex-env-lookup "core_clk_i" env) 0))
            :in-theory (e/d (fq468-projection-product-register-form svexlist-eval
                             svex-eval-of-quoted svex-apply)
                            (4vec-? 4vec-?* 4vec-bitand 4vec-bitnot 4vec-concat
                             svex-env-lookup fq468-projection-product-svar))
            :do-not-induct t))
   :rule-classes nil))

(defmacro fq468-prove-compiled-idle-product (tile)
  (let* ((index (str::natstr tile))
         (prefix (concatenate 'string "FQ468-G50-PROJECTION-TILE-" index "-"))
         (compiled (intern-in-package-of-symbol (concatenate 'string prefix "COMPILED-PRODUCT-MUX") 'fq468))
         (holds (intern-in-package-of-symbol (concatenate 'string prefix "IDLE-PRODUCT-MUX-RETAINS-BOTH-RAILS") 'fq468)))
    `(progn
       (local (defthm ,compiled
         (equal (svex-lookup (fq468-projection-product-svar ,tile "product_q" 0)
                             (fsm->values (g50-candidate-board-fsm)))
                (fq468-projection-product-register-form ,tile))
         :hints (("Goal" :in-theory (enable (:e fq468-projection-product-register-form)
                                            (:e fq468-projection-product-svar)
                                            (:e svex-lookup) (:e fsm->values)
                                            (:e g50-candidate-board-fsm))))
         :rule-classes nil))
       (defthm ,holds
         (let* ((fsm (g50-candidate-board-fsm))
                (env (fsm-step-env input state-env (fsm->nextstate fsm))))
           (implies (or (equal (svex-env-lookup "core_clk_i" env) 0)
                        (and (equal (svex-env-lookup "core_clk_i" env) 1)
                             (equal (svex-env-lookup (make-svar :name "core_clk_i" :delay 1) env) 0)
                             (equal (svex-env-lookup (fq468-projection-product-svar ,tile "op_valid_q" 1) env) 0)))
                    (equal (svex-env-lookup (fq468-projection-product-svar ,tile "product_q" 0)
                                           (fsm-step-outs input state-env fsm))
                           (4vec-concat 26 (svex-env-lookup
                                            (fq468-projection-product-svar ,tile "product_q" 1) env) 0))))
         :hints (("Goal"
                  :use (,compiled
                        (:instance fq468-projection-product-register-form-holds-when-idle
                                   (tile ,tile)
                                   (env (fsm-step-env input state-env
                                                      (fsm->nextstate (g50-candidate-board-fsm))))))
                  :in-theory (e/d (fsm-step-outs)
                                  (fsm-step-env g50-candidate-board-fsm fsm->nextstate fsm->values
                                   (:e g50-candidate-board-fsm) (:e fq468-projection-product-register-form)
                                   svex-lookup svex-env-lookup svex-eval svex-alist-eval
                                   fq468-projection-product-svar 4vec-concat))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-compiled-idle-product 0)
(fq468-prove-compiled-idle-product 1)
(fq468-prove-compiled-idle-product 2)
(fq468-prove-compiled-idle-product 3)
