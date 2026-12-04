(in-package "SV")
(include-book "native-public-tx-ordered" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-tx-evaluate-paired-keys
 (implies (and (svarlist-p keys) (equal (len keys) (len terms)))
  (equal (svex-alist-eval (pairlis$ keys terms) env) (pairlis$ keys (svexlist-eval terms env))))
 :hints (("Goal" :induct (pairlis$ keys terms) :in-theory (e/d (svarlist-p svex-alist-eval pairlis$ svexlist-eval len)
                                         (svex-eval))))))
(local (defthmd s14-tx-evaluate-values-in-order
 (implies (svex-alist-p alist)
   (equal (svexlist-eval (strip-cdrs alist) env) (strip-cdrs (svex-alist-eval alist env))))
 :hints (("Goal" :induct (len alist) :in-theory (e/d (svex-alist-p strip-cdrs svexlist-eval svex-alist-eval) (svex-eval))))))
(local (defthmd s14-tx-pairing-keys-of-evaluation
 (implies (svex-alist-p alist)
  (equal (pairlis$ (strip-cars alist) (strip-cdrs (svex-alist-eval alist env)))
         (svex-alist-eval alist env)))
 :hints (("Goal" :induct (len alist) :in-theory (e/d (svex-alist-p strip-cars strip-cdrs pairlis$ svex-alist-eval) (svex-eval))))))
(defund s14-public-low-response-values (env)
 (strip-cdrs (svex-alist-eval (s14-public-terms-of-fields *s14-public-reply-source* :low) env)))
(defund s14-public-serializer-reference-inputs (env)
 (b* ((s (s14-fitted-transmitter-view env)) (reply (s14-public-low-response-values env)))
  (pairlis$ *s14-reply-signals* (append (car s) reply (list (car (s14-tx-outputs (cadr s)))
                                                            (svex-env-lookup "service_rst_n" env))))))
(local (defthmd s14-tx-variable-evaluation
 (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(defthmd s14-public-ready-pin-is-from-the-prior-transmitter
 (equal (svex-eval (s14-public-native-ready-form) env)
        (car (s14-tx-outputs (s14-public-state-view *s14-public-tx-state* env))))
 :hints (("Goal" :use ((:instance s14-tx-pairing-keys-of-evaluation
                       (alist (s14-public-terms-of-fields *s14-public-tx-state* :old))))
   :in-theory (union-theories '(s14-public-native-ready-form s14-public-state-view s14-tx-outputs
      svex-rewrite-top-correct svex-eval-of-svex-subst svexlist-eval car-cons cdr-cons
      (:e svex-alist-p) (:e s14-public-terms-of-fields) (:e car) (:e cdr) (:e strip-cars))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-serializer-source-args-shape
 (and (equal (len (s14-public-ordered-serializer-args)) 11)
      (svex-alist-p (s14-public-terms-of-fields *s14-public-serializer-state* :old))
      (svex-alist-p (s14-public-terms-of-fields *s14-public-reply-source* :low)))
 :hints (("Goal" :in-theory (union-theories '((:e s14-public-ordered-serializer-args) (:e len)
    (:e svex-alist-p) (:e s14-public-terms-of-fields)) (theory 'minimal-theory))))))
(local (defthmd s14-serializer-ordered-map-evaluates
 (equal (svex-alist-eval (s14-public-ordered-serializer-env) env)
         (pairlis$ *s14-reply-signals* (svexlist-eval (s14-public-ordered-serializer-args) env)))
 :hints (("Goal" :use (s14-serializer-source-args-shape (:instance s14-tx-evaluate-paired-keys
     (keys *s14-reply-signals*) (terms (s14-public-ordered-serializer-args))))
   :in-theory (union-theories '(s14-public-ordered-serializer-env (:e svarlist-p) (:e len))
                             (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-serializer-eval-two-expressions
 (equal (svexlist-eval (list a b) env) (list (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable svexlist-eval)))))
(defthmd s14-serializer-substitution-presents-the-ordered-ten-ports-and-reset
 (equal (svex-alist-eval (s14-public-ordered-serializer-env) env) (s14-public-serializer-reference-inputs env))
 :hints (("Goal" :use (s14-serializer-source-args-shape s14-serializer-ordered-map-evaluates
   (:instance s14-tx-evaluate-values-in-order (alist (s14-public-terms-of-fields *s14-public-serializer-state* :old)))
   (:instance s14-tx-evaluate-values-in-order (alist (s14-public-terms-of-fields *s14-public-reply-source* :low))))
   :in-theory (union-theories '(s14-public-serializer-reference-inputs
       s14-public-low-response-values s14-fitted-transmitter-view s14-public-state-view
       s14-public-ordered-serializer-args svexlist-eval-of-append s14-tx-variable-evaluation
       s14-public-ready-pin-is-from-the-prior-transmitter car-cons cdr-cons
       s14-serializer-eval-two-expressions) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun s14-public-original-field-widths (fields)
 (if (endp fields) nil (cons (list (caar fields) (caddar fields)) (s14-public-original-field-widths (cdr fields)))))
(local (defthmd s14-fitted-delayed-fields-are-source-field-env
 (implies (s14-public-finite-fields-p fields)
  (equal (svex-alist-eval (s14-delay-vars (s14-public-terms-of-fields fields :old)) env)
            (s14-field-env (s14-public-original-field-widths fields) (s14-public-state-view fields env))))
 :hints (("Goal" :induct (s14-public-finite-fields-p fields)
     :in-theory (e/d (s14-public-finite-fields-p s14-delay-vars s14-public-terms-of-fields svex-alist-eval
           s14-public-original-field-widths s14-field-env s14-public-state-view strip-cdrs s14-old-pin)
           (s14-public-control-word s14-public-finite-width-p svex-eval))))))
(defund s14-public-unit-reference-inputs (env)
 (b* ((args (svexlist-eval *s14-tx-child-eqs* (s14-public-serializer-reference-inputs env)))
      (rst (svex-env-lookup "service_rst_n" env)) (unit (cadr (s14-fitted-transmitter-view env))))
   (append (list (cons "clk" 1) (s14-old-pin "clk" 0) (cons "rst_n" rst) (s14-old-pin "rst_n" rst)
                 (s14-old-pin "byte_valid_i" (car args)) (s14-old-pin "byte_i" (cadr args)))
           (s14-field-env *s14-tx-fields* unit))))
(local (defthmd s14-reply-eval-first-two-inputs
 (implies (<= 2 (len xs))
   (and (equal (svex-eval (car xs) env) (car (svexlist-eval xs env)))
        (equal (svex-eval (cadr xs) env) (cadr (svexlist-eval xs env)))))
 :hints (("Goal" :expand ((svexlist-eval xs env) (svexlist-eval (cdr xs) env))
    :cases ((consp xs) (consp (cdr xs))) :in-theory (enable len) :do-not-induct t))))
(local (defthmd s14-prior-tx-uses-identical-field-keys
 (equal (s14-field-env (s14-public-original-field-widths *s14-public-tx-state*) vals)
        (s14-field-env *s14-tx-fields* vals))
 :hints (("Goal" :in-theory (union-theories '(s14-field-env (:e s14-public-original-field-widths)
   (:e car) (:e cdr) (:e endp)) (theory 'minimal-theory)) :do-not-induct t))))
(defun s14-public-transmitter-port-alist (rst valid byte)
 (list (cons "clk" 1) (s14-old-pin "clk" 0) (cons "rst_n" rst) (s14-old-pin "rst_n" rst)
       (s14-old-pin "byte_valid_i" valid) (s14-old-pin "byte_i" byte)))
(local (defthmd s14-evaluate-three-clocked-transmitter-inputs
 (equal (svex-alist-eval (s14-public-transmitter-port-alist rst valid byte) env)
        (s14-public-transmitter-port-alist (svex-eval rst env) (svex-eval valid env) (svex-eval byte env)))
 :hints (("Goal" :in-theory (e/d (s14-public-transmitter-port-alist s14-old-pin svex-alist-eval) (svex-eval))
         :do-not-induct t))))
(local (defthmd s14-uart-child-substitution-retains-two-ports
 (equal (len (svexlist-subst xs src)) (len xs))
 :hints (("Goal" :induct (len xs) :in-theory (enable svexlist-subst len)))))
(local (defthmd s14-ordered-tx-is-port-prefix-and-old-fields
 (b* ((args (svexlist-subst *s14-tx-child-eqs* (s14-public-ordered-serializer-env))))
 (equal (s14-public-ordered-tx-unit-env)
  (append (s14-public-transmitter-port-alist (svex-var "service_rst_n") (car args) (cadr args))
          (s14-delay-vars (s14-public-terms-of-fields *s14-public-tx-state* :old)))))
 :hints (("Goal" :in-theory (union-theories '(s14-public-ordered-tx-unit-env s14-public-transmitter-port-alist)
                                  (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-unit-reference-is-port-prefix-and-old-fields
 (b* ((args (svexlist-eval *s14-tx-child-eqs* (s14-public-serializer-reference-inputs env))))
 (equal (s14-public-unit-reference-inputs env)
   (append (s14-public-transmitter-port-alist (svex-env-lookup "service_rst_n" env) (car args) (cadr args))
           (s14-field-env *s14-tx-fields* (s14-public-state-view *s14-public-tx-state* env)))))
 :hints (("Goal" :in-theory (union-theories '(s14-public-unit-reference-inputs s14-public-transmitter-port-alist
                  s14-fitted-transmitter-view car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-physical-ordered-tx-unit-ports-are-the-serialized-byte
 (equal (svex-alist-eval (s14-public-ordered-tx-unit-env) env) (s14-public-unit-reference-inputs env))
 :hints (("Goal" :use ((:instance s14-reply-eval-first-two-inputs
                     (xs (svexlist-subst *s14-tx-child-eqs* (s14-public-ordered-serializer-env))))
       (:instance s14-fitted-delayed-fields-are-source-field-env (fields *s14-public-tx-state*)))
  :in-theory (union-theories '(s14-ordered-tx-is-port-prefix-and-old-fields
      s14-unit-reference-is-port-prefix-and-old-fields s14-evaluate-three-clocked-transmitter-inputs
      s14-uart-child-substitution-retains-two-ports s14-serializer-substitution-presents-the-ordered-ten-ports-and-reset
      s14-prior-tx-uses-identical-field-keys s14-tx-variable-evaluation svex-alist-eval-of-append
      svexlist-eval-of-svexlist-subst (:e s14-public-finite-fields-p) (:e len)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))
