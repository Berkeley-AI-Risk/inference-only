(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ac-both-input-banks-use-the-fitted-thirty-two-read-lanes
                   'acl2::untranslated-theorem nil (w state))
         '(implies (booleanp high) (equal (svex-eval (ts-ac-q high t) env) (svex-eval (ts-ac-plane-next high) env))))
  (equal (getpropc 'ts-ac-output-projections-read-the-current-input-column-and-hold-it
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ac-clock-p bank age row env) (member-equal age '(0 1)) (booleanp bank))
   (and (equal (svex-eval (ts-ac-read-enable bank) env) (if (equal age 0) 1 0))
        (implies (equal age 0)
          (equal (svex-eval (ts-ac-read-base bank) env) (* 32 row))))))
  (equal (getpropc 'ts-ac-a-qualified-read-loads-the-addressed-projection-plane
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-ac-clock-p high 0 row env))
  (equal (svex-eval (ts-ac-q high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-ac-bank high) env)))))
  (equal (getpropc 'ts-ac-a-qualified-hold-keeps-the-projection-output
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-ac-clock-p high 1 row env))
   (equal (svex-eval (ts-ac-q high t) env) (4vec-concat 32 (svex-eval (ts-ac-q high nil) env) 0))))
  (equal (getpropc 'ts-ac-both-output-projections-deliver-the-original-addressed-activation-at-issue
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
   (implies (and (booleanp high) (ts-qn-bits-p p) (ts-qn-bits-p q)
                 (ts-ac-clock-p high 0 column read) (ts-ac-clock-p high 1 column hold))
     (equal (svex-eval (ts-mw-activation (if high 85 54)) issue)
            (ts-ac-source-word high column prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-activation-fetch-events-match)
