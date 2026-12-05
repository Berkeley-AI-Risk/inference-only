(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fk-all-192-clocks-follow-the-real-decoder-through-the-next-row-or-projection
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fk-site-p row ell pos limit) (natp offset) (< offset 192))
    (ts-fk-reference-step offset row ell pos limit)))
  (equal (getpropc 'ts-fk-alignment-determines-the-active-clock-and-physical-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fk-site-p row ell pos limit) (natp i) (< i 192) (ts-fk-aligned-p i row ell pos limit env)
               (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) env) (equal (svex-eval (ts-gain-row) env) row)
        (ts-engine-active-p env) (< (nth 2 (ts-body-state env)) 99))))
  (equal (getpropc 'ts-fk-a-live-swiglu-clock-advances-the-fitted-cursor-and-keeps-the-engine-invariants
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (ts-fk-site-p row ell pos limit) (natp i) (< i 192) (ts-qn-bits-p p)
       (ts-fk-aligned-p i row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0)
       (ts-exp-source-ready-p env) (ts-div-source-ready-p env))
    (ts-fk-aligned-p (1+ i) row ell pos limit next))))
  (equal (getpropc 'ts-fk-only-the-two-issue-clocks-need-arithmetic-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fk-site-p row ell pos limit) (natp i) (< i 192) (ts-fk-aligned-p i row ell pos limit env)
       (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-fk-source-p i env))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
  (equal (getpropc 'ts-fk-one-starting-coordinate-determines-every-clock-of-the-activation-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 192) (ts-fk-site-p row ell pos limit) (ts-fk-two-inputs-p n pins prior)
      (ts-fk-aligned-p 0 row ell pos limit (ts-mp-env-at 0 pins prior)) (ts-nc-live-window-p n pins prior))
   (ts-fk-aligned-p n row ell pos limit (ts-mp-env-at n pins prior))))
  (equal (getpropc 'ts-fk-every-observed-clock-has-the-specified-program-counter-age-and-row
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-fk-start-p row ell pos limit pins prior) (natp n) (<= n 192) (natp i) (< i n)
     (ts-fk-two-inputs-p n pins prior) (ts-nc-live-window-p n pins prior))
   (and (ts-fk-aligned-p i row ell pos limit env) (ts-qn-bits-p (nth i pins))
        (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) env) (equal (svex-eval (ts-gain-row) env) row)
        (implies (< i 58) (ts-fs-pin-p i row pins prior))))))
  (equal (getpropc 'ts-fk-one-row-entry-supplies-the-prefix-used-by-the-trained-arithmetic
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fk-start-p row ell pos limit pins prior) (natp n) (<= n 58)
     (ts-fk-two-inputs-p n pins prior) (ts-nc-live-window-p n pins prior)) (ts-fs-prefix-p n row pins prior)))
  (equal (getpropc 'ts-fk-the-divider-receives-a-positive-divisor-before-the-controller-tests-it
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at 58 pins prior)))
  (implies (and (ts-fk-start-p row ell pos limit pins prior) (ts-fk-source-p 9 (ts-mp-env-at 9 pins prior))
      (ts-fy-entry-p row ram tape prior) (ts-nc-live-window-p 58 pins prior))
     (and (ts-fs-run-p row pins prior) (ts-fk-source-p 58 env) (ts-fd-operands-p 82 env)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-swiglu-clock-sequence-events-match)
