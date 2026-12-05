(in-package "SV")

(assert-event
 (and
  (ts-head-weight-check-planes 160)
  (equal (getpropc 'ts-head-weight-age-zero-uses-the-tied-embedding-offset
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-head-clock-live-mac-p env)
                   (equal (svex-eval (ts-head-weight-gated-address) env)
                          (svex-eval (ts-head-weight-reference-address) env))))
  (equal (getpropc 'ts-head-weight-enables-only-the-selected-embedding-bank
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-head-clock-live-mac-p env)
                   (equal (svex-eval (ts-head-weight-port-enables) env)
                          (svex-eval (ts-head-weight-reference-enables) env))))
  (equal (getpropc 'ts-head-weight-bank-register-captures-and-holds-the-selection
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-head-clock-live-mac-p env)
                   (equal (svex-eval (ts-head-weight-selector t) env)
                          (svex-eval (ts-head-weight-reference-selector) env))))
  (equal (getpropc 'ts-head-weight-multiplier-retains-the-selected-physical-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-head-clock-live-mac-p env)
                        (member-equal bank '(0 1))
                        (unsigned-byte-p 10 (svex-eval (ts-head-weight-bank-word bank) env))
                        (equal (svex-eval (ts-head-weight-selector nil) env) bank))
                   (equal (svex-eval (ts-head-arithmetic-field :weight) env)
                          (svex-eval (ts-head-weight-bank-word bank) env))))))

(in-package "ACL2")
(value-triple :sampled-fitted-head-weight-events-match)
