(in-package "SV")

(include-book "projection-native-product-latches" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm fq468-projection-fsm-extract-defines-the-state-keys
  (iff (svex-env-boundp key (svex-env-extract keys env))
       (member (svar-fix key) (svarlist-fix keys)))
  :hints (("Goal" :in-theory (enable svex-env-extract svarlist-fix svex-env-boundp)))))

(local (defthm fq468-projection-fsm-step-environment-reads-the-state
  (implies (member (svar-fix key) (svex-alist-keys nextstate))
           (equal (svex-env-lookup key (fsm-step-env input state-env nextstate))
                  (svex-env-lookup key state-env)))
  :hints (("Goal"
           :in-theory (e/d (fsm-step-env)
                           (svex-env-extract svex-env-lookup svex-env-boundp svex-alist-keys))))))

(local (defthm fq468-projection-product-word-truncation-is-idempotent
  (equal (4vec-concat 26 (4vec-concat 26 product 0) 0)
         (4vec-concat 26 product 0))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec-zero-ext
                                    4vec 4vec->upper 4vec->lower
                                    2vec-p 2vec->val bitops::loghead-of-loghead-1)))))

(defmacro fq468-prove-projection-product-idle-clock (tile)
  (let* ((prefix (concatenate 'string "FQ468-G50-PROJECTION-TILE-" (str::natstr tile) "-"))
         (keys (intern-in-package-of-symbol (concatenate 'string prefix "PRODUCT-STATE-KEYS") 'fq468))
         (mux (intern-in-package-of-symbol (concatenate 'string prefix "IDLE-PRODUCT-MUX-RETAINS-BOTH-RAILS") 'fq468))
         (latches (intern-in-package-of-symbol (concatenate 'string prefix "LATCHES-PRODUCT-AND-VALID-OUTPUTS") 'fq468))
         (theorem (intern-in-package-of-symbol (concatenate 'string prefix "IDLE-CLOCK-PRESERVES-THE-PHYSICAL-PRODUCT") 'fq468))
         (fsm '(g50-candidate-board-fsm))
         (next `(fsm->nextstate ,fsm))
         (before '(make-svar :name "core_clk_i" :delay 1))
         (product `(fq468-projection-product-svar ,tile "product_q" 0))
         (valid `(fq468-projection-product-svar ,tile "op_valid_q" 0))
         (product-state `(fq468-projection-product-svar ,tile "product_q" 1))
         (valid-state `(fq468-projection-product-svar ,tile "op_valid_q" 1))
         (rise-state `(fsm-step low initial ,next))
         (after-state `(fsm-step rise ,rise-state ,next)))
    `(progn
       (local (defthm ,keys
         (and (member (svar-fix ,before) (svex-alist-keys ,next))
              (member (svar-fix ,product-state) (svex-alist-keys ,next))
              (member (svar-fix ,valid-state) (svex-alist-keys ,next)))
         :hints (("Goal" :in-theory (enable (:e g50-candidate-board-fsm)
                                            (:e fq468-projection-product-svar)
                                            (:e fsm->nextstate) (:e svex-alist-keys))))))
       (defthm ,theorem
         (let* ((low-env (fsm-step-env low initial ,next))
                (rise-env (fsm-step-env rise ,rise-state ,next))
                (after-env (fsm-step-env after ,after-state ,next))
                (low-out (fsm-step-outs low initial ,fsm))
                (after-out (fsm-step-outs after ,after-state ,fsm)))
           (implies (and (equal (svex-env-lookup "core_clk_i" low-env) 0)
                         (equal (svex-env-lookup "core_clk_i" rise-env) 1)
                         (equal (svex-env-lookup "core_clk_i" after-env) 0)
                         (equal (4vec-1mask (svex-env-lookup (svar-change-override ,product :test) low-env)) 0)
                         (equal (4vec-1mask (svex-env-lookup (svar-change-override ,valid :test) low-env)) 0)
                         (equal (4vec-1mask (svex-env-lookup (svar-change-override ,product :test) rise-env)) 0)
                         (equal (4vec-1mask (svex-env-lookup (svar-change-override ,valid :test) rise-env)) 0)
                         (equal (4vec-concat 1 (svex-env-lookup ,valid low-out) 0) 0))
                    (equal (svex-env-lookup ,product after-out) (svex-env-lookup ,product low-out))))
         :hints (("Goal"
                  :use (,keys
                        (:instance ,latches (input low) (state-env initial))
                        (:instance ,latches (input rise) (state-env ,rise-state))
                        (:instance ,mux (input low) (state-env initial))
                        (:instance ,mux (input rise) (state-env ,rise-state))
                        (:instance ,mux (input after) (state-env ,after-state))
                        (:instance fq468-projection-fsm-step-environment-reads-the-state
                                   (key ,before) (input rise) (state-env ,rise-state) (nextstate ,next))
                        (:instance fq468-projection-fsm-step-environment-reads-the-state
                                   (key ,valid-state) (input rise) (state-env ,rise-state) (nextstate ,next))
                        (:instance fq468-projection-fsm-step-environment-reads-the-state
                                   (key ,product-state) (input rise) (state-env ,rise-state) (nextstate ,next))
                        (:instance fq468-projection-fsm-step-environment-reads-the-state
                                   (key ,product-state) (input after) (state-env ,after-state) (nextstate ,next))
                        (:instance fq468-g50-projection-fsm-saves-the-clock-input
                                   (input low) (state-env initial)))
                  :in-theory (disable (:e g50-candidate-board-fsm)
                                      g50-candidate-board-fsm fsm->nextstate fsm-step fsm-step-outs fsm-step-env
                                      svex-env-lookup svex-lookup member-svex-alist-keys 4vec-concat 4vec-1mask
                                      fq468-projection-product-svar svar-change-override)
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-projection-product-idle-clock 0)
(fq468-prove-projection-product-idle-clock 1)
(fq468-prove-projection-product-idle-clock 2)
(fq468-prove-projection-product-idle-clock 3)
