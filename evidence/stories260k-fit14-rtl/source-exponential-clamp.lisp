(in-package "SV")

(include-book "source-address-buses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-exponential" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The symbolic clamp proof uses the extracted core address expression.
; The observation theorems connect that expression to the configured ROM port.

(defund s260-exp-index-expression ()
  (nth 3 (s260-address-rhs)))

(defthmd s260-exp-index-expression-only-uses-argument-zero
  (equal (svex-vars (s260-exp-index-expression)) (list "arg0"))
  :hints (("Goal" :in-theory (union-theories '((:e s260-exp-index-expression) (:e svex-vars))
                                    (theory 'minimal-theory)))))

(fgl::def-fgl-thm s260-exp-index-computes-the-reference-clamp
  (implies (unsigned-byte-p 64 word)
           (equal (svex-eval (s260-exp-index-expression) (list (cons "arg0" word)))
                  (max 0 (min 4096 (logext 64 word)))))
  :rule-classes nil)

(defthmd s260-the-exponential-index-uses-only-the-sampled-argument
  (equal (svex-eval (s260-exp-index-expression) env)
         (svex-eval (s260-exp-index-expression)
                    (list (cons "arg0" (svex-env-lookup "arg0" env)))))
  :hints (("Goal" :use (s260-exp-index-expression-only-uses-argument-zero
                   (:instance svex-eval-when-envs-agree
                     (x (s260-exp-index-expression)) (env1 env)
                     (env2 (list (cons "arg0" (svex-env-lookup "arg0" env))))))
           :in-theory (enable svex-envs-agree svex-env-lookup))))

(defthmd s260-the-fourth-address-output-is-the-exponential-index
  (equal (nth 3 (s260-port-values (s260-address-output-paths) pre))
         (s260-core-pin "exp_index" pre))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-core-pin (:e s260-address-output-paths)))))

(defthmd s260-the-physical-address-environment-reads-argument-zero
  (equal (svex-env-lookup "arg0" (s260-physical-address-env pre))
         (s260-core-pin "arg0" pre))
  :hints (("Goal" :in-theory (enable s260-physical-address-env s260-address-input-paths
                                    s260-port-values s260-pin s260-core-pin svex-env-lookup))))

(defthmd s260-the-fourth-expression-can-be-evaluated-directly
  (implies (consp (cdddr xs))
           (equal (nth 3 (svexlist-eval xs env)) (svex-eval (nth 3 xs) env)))
  :hints (("Goal" :expand ((svexlist-eval xs env)
                            (svexlist-eval (cdr xs) env)
                            (svexlist-eval (cddr xs) env)
                            (svexlist-eval (cdddr xs) env))
           :in-theory (disable svex-eval)
           :do-not-induct t)))

(defthmd s260-the-compiled-address-expressions-have-four-entries
  (consp (cdddr (s260-address-rhs)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-address-rhs) (:e car) (:e cdr) (:e consp))
                                    (theory 'minimal-theory)))))

(defthmd s260-the-compiled-source-exponential-index-is-the-clamp-of-its-sampled-argument
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (word (s260-core-pin "arg0" pre)))
    (implies (unsigned-byte-p 64 word)
             (equal (s260-core-pin "exp_index" pre) (max 0 (min 4096 (logext 64 word))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-physical-address-mux s260-the-compiled-address-expressions-have-four-entries
                 (:instance s260-the-fourth-address-output-is-the-exponential-index
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                 (:instance s260-the-physical-address-environment-reads-argument-zero
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                 (:instance s260-the-fourth-expression-can-be-evaluated-directly
                   (xs (s260-address-rhs))
                   (env (s260-physical-address-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
                 (:instance s260-the-exponential-index-uses-only-the-sampled-argument
                   (env (s260-physical-address-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
                 (:instance s260-exp-index-computes-the-reference-clamp
                   (word (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
           :in-theory (union-theories '(s260-exp-index-expression) (theory 'minimal-theory)))))

(defconst *s260-exponential-core-contacts* '("exp_index" "exp_valid" "exp_value" "exp_fault" "exp_range"))
(defconst *s260-exponential-module-contacts* '("index_i" "response_valid_o" "value_o" "response_fault_o" "range_fault_o"))

(defthmd s260-exponential-port-contacts-are-bound-to-the-core
  (s260-projected-circuit-okp (s260-exp-paths *s260-exponential-module-contacts*)
                             (s260-child-paths '("core") *s260-exponential-core-contacts*)
                             *s260-exponential-core-contacts*
                             *s260-exponential-core-contacts*
                             (s260-instrumented-ports) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp)
                                                (:e s260-exp-paths) (:e s260-child-paths)
                                                (:e s260-instrumented-ports))
                                              (theory 'minimal-theory)))))

(defthmd s260-the-low-exponential-contacts-match-the-core-pins
  (let ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (equal (s260-port-values (s260-exp-paths *s260-exponential-module-contacts*) pre)
           (s260-port-values (s260-child-paths '("core") *s260-exponential-core-contacts*) pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-exponential-port-contacts-are-bound-to-the-core
                 (:instance s260-instrumented-combinational-ports
                   (outputs (s260-exp-paths *s260-exponential-module-contacts*))
                   (inputs (s260-child-paths '("core") *s260-exponential-core-contacts*))
                   (locals *s260-exponential-core-contacts*)
                   (exprs *s260-exponential-core-contacts*)))
           :in-theory (e/d (s260-port-values svexlist-eval svex-eval svex-env-lookup
                             svex-kind svex-var->name pairlis$)
                           (s260-instrumented-rise))
           :do-not-induct t)))

(defthm stories260k-rtl-the-exponential-request-index-clamps-the-signed-sampled-argument
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (word (s260-core-pin "arg0" pre)))
    (implies (unsigned-byte-p 64 word)
             (equal (s260-pin '("core" "exponential" . "index_i") pre)
                    (max 0 (min 4096 (logext 64 word))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-compiled-source-exponential-index-is-the-clamp-of-its-sampled-argument
                 s260-the-low-exponential-contacts-match-the-core-pins)
           :in-theory (union-theories '(s260-port-values s260-pin s260-core-pin
                                       (:e s260-exp-paths) (:e s260-child-paths)
                                       (:e consp) (:e car) (:e cdr) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
