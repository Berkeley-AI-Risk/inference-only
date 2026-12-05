(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-gm-all-general-multiplies-route-the-signed-limbs-to-the-product-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (equal (svex-eval (ts-gm-parts-guard nil) env) 1)
   (equal (svex-eval (ts-norm-a "product" t) env) (svex-eval (ts-factor-combined-product) env))))
  (equal (getpropc 'ts-gm-all-twenty-six-instructions-write-the-exact-signed-product
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc *ts-gm-program-counters*) (ts-factor-clock-p pc 3 env)
               (integerp x) (integerp y) (ts-factor-latched-p x y env))
    (equal (svex-eval (ts-norm-a "product" t) env) (loghead 64 (* (logext 47 x) (logext 33 y))))))
  (equal (getpropc 'ts-rms-issuing-the-two-operands-fills-both-fitted-multipliers
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-rms-factor scale t) env)) (y (svex-eval (ts-rms-factor scale nil) env)))
 (implies (and (booleanp scale) (ts-qn-bits-p p) (equal (svex-eval (ts-rms-enable scale :args) env) 1)
               (integerp x) (signed-byte-p 33 y))
        (ts-factor-latched-p x y next))))
  (equal (getpropc 'ts-rms-all-six-sites-multiply-the-physical-operands-on-consecutive-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
 (implies (and (booleanp scale) (member-equal pc (ts-rms-sites scale)) (ts-qn-bits-p p)
               (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (ts-rms-input-p scale env))
    (equal (svex-eval (ts-norm-a "product" t) next)
       (loghead 64 (* (logext 47 (ts-rms-x scale env)) (logext 33 (ts-rms-y scale env))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-general-multiply-events-match)
