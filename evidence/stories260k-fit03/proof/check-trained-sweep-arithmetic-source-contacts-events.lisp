(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-issue-indexed-operands-agree-with-the-qualified-list-history
                   'acl2::untranslated-theorem nil (w state))
         '(implies (natp n)
  (equal (ts-exp-contacts-p (ts-fb-ticks n 0 pins) prior) (ts-issue-indexed-contacts-p n pins prior))))
  (equal (getpropc 'ts-issue-only-the-newly-reached-clock-needs-an-operand-proof
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior)
        (ts-exp-contacts-p (ts-fb-ticks i 0 pins) prior)
        (ts-div-source-ready-p (ts-mp-env-at i pins prior))
        (ts-exp-source-ready-p (ts-mp-env-at i pins prior)))
    (ts-exp-contacts-p (ts-fb-ticks (1+ i) 0 pins) prior)))
  (equal (getpropc 'ts-issue-the-current-probability-cell-is-reached-without-assuming-future-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-issue-probability-start-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
        (ts-probs-inputs-through head col pos prior) (ts-nc-live-window-p (ts-probs-time head col pos) pins prior))
   (ts-probs-prefix head col ell pos limit pins prior)))
  (equal (getpropc 'ts-issue-the-probability-sweep-supplies-the-original-score-difference-at-the-exponential-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((begin (ts-probs-time head col pos)) (issue (+ 9 begin)) (env (ts-mp-env-at issue pins prior)))
  (implies (and (ts-issue-probability-start-p ell pos limit pins prior)
         (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs-through head col pos prior)
         (ts-nc-live-window-p (1+ issue) pins prior))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env)))))
  (equal (getpropc 'ts-issue-the-reached-weighted-value-sweep-prepares-each-attention-divider
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-vwalk-span pos)) (i (+ start (* 128 n) 2)) (env (ts-mp-env-at i pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior)
        (ts-vdot-inputs-through 7 pos 7 ell pos prior) (ts-vns-heads-ready-p 8 prior)
        (natp n) (< n 64) (ts-nc-live-window-p (1+ i) pins prior))
   (and (ts-div-source-ready-p env) (ts-exp-source-ready-p env)))))
  (equal (getpropc 'ts-issue-the-swiglu-sweep-plumbs-the-operands-at-each-reached-row
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (* 192 n)) (env (ts-mp-env-at (+ start i) pins prior)))
  (implies (and (natp n) (natp row) (< (+ row n) 172) (natp i) (< i 192)
      (ts-fi-entry-p row ell pos limit pins prior) (ts-fz-inputs-p (1+ n) row ram tape prior)
      (ts-nc-live-window-p (+ start (1+ i)) pins prior))
    (and (ts-div-source-ready-p env) (ts-exp-source-ready-p env)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-sweep-arithmetic-source-contacts-events-match)
