(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-factor-each-physical-dsp-produces-the-signed-product
                   'acl2::untranslated-theorem nil (w state))
         '(let ((a (svex-eval (ts-factor-dsp high t nil) env)) (b (svex-eval (ts-factor-dsp high nil nil) env)))
  (implies (and (booleanp high) (integerp a) (integerp b))
      (equal (svex-eval (ts-factor-part high) env) (loghead 63 (* (logext 27 a) (logext 36 b)))))))
  (equal (getpropc 'ts-factor-the-fitted-paired-multipliers-reassemble-the-exact-signed-product
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (integerp x) (integerp y) (ts-factor-latched-p x y env))
     (equal (svex-eval (ts-factor-combined-product) env) (loghead 64 (* (logext 47 x) (logext 33 y))))))
  (equal (getpropc 'ts-factor-issuing-the-two-operands-fills-both-multipliers-on-the-next-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-factor-arg pc t) env)) (y (svex-eval (ts-factor-arg pc nil) env)))
 (implies (and (member-equal pc '(94 95)) (ts-qn-bits-p p) (equal (svex-eval (ts-factor-guard pc) env) 1)
               (integerp x) (signed-byte-p 33 y))
        (ts-factor-latched-p x y next))))
  (equal (getpropc 'ts-factor-two-physical-clocks-capture-and-multiply-the-issued-factors
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
   (implies (and (member-equal pc '(94 95)) (ts-qn-bits-p p) (ts-factor-data-p pc env)
                 (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next))
      (equal (svex-eval (ts-norm-a "product" t) next)
             (loghead 64 (* (logext 47 (ts-factor-x-value pc env)) (logext 33 (ts-factor-y-value pc env))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-normalization-multipliers-events-match)
