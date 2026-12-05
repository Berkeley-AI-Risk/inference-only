(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-service-configured-startup-establishes-idle-tape-and-serial-state
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
        (rst (caar pins)) (rx (cadar pins))
        (env (ts-row-edge-env rst rx start)))
  (implies (and (acl2::s14-pu-row-p row) (bitp rst) (bitp rx))
   (and (ts-link-agreement-p pins start (acl2::tp-rx-reset) '(0 0 0 0 0 0 0) '((0 0 0 0 0 0) (0 0 1023 0)))
        (ts-link-core-inputs-p env)
        (equal (svex-eval (ts-control-core-busy-form) env) 0)
        (equal (svex-eval (ts-control-phase-form) env) 0)
        (equal (svex-eval (ts-launch-word 7 "cached" nil) env) 0)
        (ts-lpos-tape-snapshot-p 0 -1 start nil)
        (ts-fp-safe-p start) (ts-iter-initial-engines-p pins start) (ts-dual-lut-ready-p start)
        (equal (ts-rng-configured-words env) '(1 0))
        (equal (ts-rng-current-words env) '(1 0))))))
  (equal (getpropc 'ts-service-the-parser-and-interface-types-cover-the-seed-decoder
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-parser-interface-defined-p env) (ts-parser-registers-defined-p nil env))
   (ts-settings-fields-defined-p env)))
  (equal (getpropc 'ts-service-a-fitted-cancel-bit-matches-the-independent-parser-action
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior))
        (receiver (s14-fitted-receiver-view prior))
        (byte (nth 6 (s14-rx-decode receiver)))
        (action (ts-packet-command-step (ts-packet-control-row rst rx env) byte (ts-packet-model-state nil env))))
  (implies (and (bitp rst) (s14-rxp receiver)
                (ts-parser-interface-defined-p env)
                (ts-parser-registers-defined-p nil env))
   (equal (svex-eval (ts-control-cancel-form) env)
          (if (member-equal (car action) '(:reset :clear)) 1 0)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-service-startup-and-cancel-decoder-events-match)
