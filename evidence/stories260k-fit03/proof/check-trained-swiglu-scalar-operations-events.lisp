(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fv-the-three-scalar-instructions-capture-hold-and-write-their-data
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-fv-active-p pc age env)
   (equal (svex-eval (ts-fv-side pc age t) env) (svex-eval (ts-fv-side pc age nil) env))))
  (equal (getpropc 'ts-fv-the-absolute-value-sign-selection-and-denominator-add-match-signed-arithmetic
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(75 77 80)) (ts-fv-inputs-p pc env))
   (equal (svex-eval (ts-fv-expected pc) env)
      (loghead 64 (ts-fv-model pc (svex-eval (ts-fv-gate) env) (svex-eval (ts-fv-e nil) env))))))
  (equal (getpropc 'ts-fv-all-three-swiglu-scalar-instructions-retire-the-reference-value
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-fv-aligned-p 5 pc pins prior)
   (equal (svex-eval (ts-norm-a "a_q" t) (ts-mp-env-at 5 pins prior)) (ts-fv-value pc (ts-mp-env-at 0 pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-swiglu-scalar-operations-events-match)
