(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fs-the-prefix-supplies-the-live-clock-and-pin-at-every-offset
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fs-run-p row pins prior) (natp i) (< i 58))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-fs-pc i) (ts-fs-age i) (ts-mp-env-at i pins prior))
    (implies (member-equal i '(0 1 16 17 24 25)) (equal (svex-eval (ts-gain-row) (ts-mp-env-at i pins prior)) row))
    (implies (equal i 9) (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) (ts-mp-env-at i pins prior)))))))
  (equal (getpropc 'ts-fs-the-core-produces-both-divider-operands-from-the-same-original-gate-and-up-row
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at 58 pins prior)))
  (implies (and (ts-fs-run-p row pins prior) (ts-fs-initial-p row g u prior))
   (and (equal (svex-eval (ts-fd-numerator 82) env) (ts-fs-stage 79 g u))
        (equal (svex-eval (ts-fd-denominator 82) env) (ts-fs-stage 81 g u))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-swiglu-divider-operands-events-match)
