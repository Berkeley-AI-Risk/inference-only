(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fm-the-three-swiglu-multiplies-capture-the-issued-operands-in-both-dsps
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (member-equal pc *ts-fm-multiplies*) (ts-qn-bits-p p) (ts-factor-clock-p pc 2 env) (ts-fm-inputs-p pc env))
    (ts-factor-latched-p (ts-fm-value pc t env) (ts-fm-value pc nil env) next))))
  (equal (getpropc 'ts-fm-the-fitted-dsps-produce-the-signed-swiglu-product
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (member-equal pc *ts-fm-multiplies*) (ts-qn-bits-p p) (ts-factor-clock-p pc 2 env)
                (ts-factor-clock-p pc 3 next) (ts-fm-inputs-p pc env))
     (equal (svex-eval (ts-norm-a "product" t) next)
       (loghead 64 (* (logext 47 (ts-fm-value pc t env)) (logext 33 (ts-fm-value pc nil env))))))))
  (equal (getpropc 'ts-fm-swiglu-clears-the-accumulator-adds-the-product-and-retires-to-the-selected-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc *ts-fm-multiplies*) (member-equal age '(2 3 4 5 6 7)) (ts-factor-clock-p pc age env) (ts-fm-ready-p pc age env))
  (equal (svex-eval (ts-fm-acc-side pc age t) env) (svex-eval (ts-fm-acc-side pc age nil) env))))
  (equal (getpropc 'ts-fm-the-three-swiglu-products-retire-to-their-designated-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-mp-env-at 0 pins prior)) (at (ts-mp-env-at 5 pins prior)) (product (ts-fm-product pc env)))
  (implies (ts-fm-aligned-p 5 pc pins prior)
     (equal (svex-eval (ts-norm-a (if (equal pc 81) "a_q" "b_q") t) at) product))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-swiglu-products-events-match)
