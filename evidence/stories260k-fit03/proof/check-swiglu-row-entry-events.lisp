(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fo-the-exponential-input-is-the-gate-magnitude-from-the-starting-array
                   'acl2::untranslated-theorem nil (w state))
         '(let ((x (svex-eval (ts-div-source :a) (ts-mp-env-at 9 pins prior))))
  (implies (and (ts-fk-start-p row ell pos limit pins prior) (ts-nc-live-window-p 9 pins prior) (ts-fy-entry-p row ram tape prior))
    (and (equal x (ts-fv-value 75 (ts-mp-env-at 2 pins prior))) (unsigned-byte-p 64 x)
       (equal (svex-eval (ts-fv-gate) (ts-mp-env-at 2 pins prior)) (ts-gw-word t row prior))))))
  (equal (getpropc 'ts-fo-a-live-window-contains-each-of-its-prefixes
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (natp i) (<= i n) (ts-nc-live-window-p n pins prior))
    (and (ts-nc-live-window-p i pins prior)
      (implies (< i n) (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0))))))
  (equal (getpropc 'ts-fo-the-original-gate-and-up-determine-both-arithmetic-inputs-and-the-entire-row-schedule
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-fo-row-data-p row ell pos limit pins ram tape prior)
     (and (ts-fs-run-p row pins prior) (ts-fd-operands-p 82 (ts-mp-env-at 58 pins prior))
          (ts-fk-aligned-p 192 row ell pos limit (ts-mp-env-at 192 pins prior))
          (implies (and (natp i) (< i 192))
           (and (ts-qn-bits-p (nth i pins)) (ts-fk-aligned-p i row ell pos limit (ts-mp-env-at i pins prior))
                (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) (ts-mp-env-at i pins prior))
                (equal (svex-eval (ts-gain-row) (ts-mp-env-at i pins prior)) row))))))
  (equal (getpropc 'ts-fo-the-activation-instructions-preserve-the-sum-operand-latch
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) '(75 76 77 78 79 80 81 82 83))
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env))))
  (equal (getpropc 'ts-fo-row-entry-and-live-clocks-supply-both-lookup-and-divider-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
     (ts-fo-row-data-p row ell pos limit pins ram tape prior)))
  (equal (getpropc 'ts-fo-an-uncancelled-row-from-entry-reaches-its-successor-and-retains-the-lookup-latch
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
    (and (ts-fk-aligned-p 192 row ell pos limit (ts-mp-env-at 192 pins prior))
        (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 192 pins prior))
               (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 0 pins prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-swiglu-row-entry-events-match)
