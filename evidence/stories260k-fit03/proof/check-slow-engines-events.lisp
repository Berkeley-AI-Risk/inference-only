(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-slow-engine-fields-agree-with-their-expected-transition
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp root) (member-equal field '(:busy :valid :iteration)) (ts-slow-input-ready-p root env))
   (equal (svex-eval (ts-slow-field root field t) env) (svex-eval (ts-slow-reference root field) env))))
  (equal (getpropc 'ts-slow-engine-reference-is-the-independent-digit-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((s (ts-slow-state root env)) (expected (ts-slow-service-next root env)))
  (implies (and (booleanp root) (member-equal field '(:busy :valid :iteration)) (ts-slow-input-ready-p root env)
                (implies (equal (car s) 1) (<= (caddr s) (if root 22 63))))
           (equal (svex-eval (ts-slow-reference root field) env)
                  (case field (:busy (car expected)) (:valid (cadr expected)) (otherwise (caddr expected)))))))
  (equal (getpropc 'ts-slow-fitted-registers-take-one-independent-arithmetic-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (s (ts-slow-state root before)))
  (implies (and (booleanp root) (bitp rst) (bitp rx) (ts-slow-input-ready-p root before)
                (implies (equal (car s) 1) (<= (caddr s) (if root 22 63))))
           (equal (ts-slow-state root after) (ts-slow-service-next root before)))))
  (equal (getpropc 'ts-slow-the-cancel-or-reset-signal-initializes-every-engine-control
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp root) (bitp rst) (bitp rx) (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env rst rx prior)) 1))
   (equal (ts-slow-state root (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))) '(0 0 0))))))

(in-package "ACL2")
(value-triple :sampled-fitted-slow-engines-events-match)
