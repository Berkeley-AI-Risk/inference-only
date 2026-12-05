(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-settings-the-fitted-decoder-implements-the-three-service-tests
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-settings-fields-defined-p env)
           (and (equal (svex-eval (ts-row-pre-contact-term "seed_write") env) (if (ts-settings-accepted-p env) 1 0))
                (equal (svex-eval (ts-control-cancel-form) env) (if (ts-settings-canceled-p env) 1 0))
                (equal (svex-eval (ts-cdf-commit-form) env) (if (ts-settings-commit-p env) 1 0)))))
  (equal (getpropc 'ts-settings-known-fields-always-decode-a-supported-generator-action
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-settings-fields-defined-p env)
           (equal (ts-rng-kind env) (ts-settings-decoded-kind env))))
  (equal (getpropc 'ts-settings-pending-register-follows-the-decoded-byte-on-a-real-edge
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (pending (svex-eval (ts-rng-pending-word) before)))
    (implies (and (bitp rst) (bitp rx) (ts-settings-fields-defined-p before))
             (equal (svex-eval (ts-rng-pending-word) after) (ts-settings-pending-after before pending)))))
  (equal (getpropc 'ts-settings-packet-history-determines-every-seed-action-and-payload
                   'acl2::untranslated-theorem nil (w state))
         '(let ((first (ts-rng-first-env pins prior next-rst next-rx))
        (end (ts-row-edge-env next-rst next-rx (ts-row-replay pins prior)))
        (steps (ts-settings-decoded-steps pins prior)))
    (implies (and (ts-settings-typed-pins-p pins prior) (equal (svex-eval (ts-rng-pending-word) first) pending))
             (and (equal (ts-rng-pin-actions pins prior) (ts-settings-actions steps pending))
                  (equal (svex-eval (ts-rng-pending-word) end)
                         (ts-settings-shift-bytes (ts-settings-captured-bytes steps) pending))))))
  (equal (getpropc 'ts-settings-word-assembled-from-sixteen-bytes-has-no-prior-state-bits
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pending (svex-eval (ts-rng-pending-word) env)))
    (implies (unsigned-byte-p 128 word)
             (equal (ts-settings-shift-bytes (ts-settings-wire-bytes 16 word) pending) word))))
  (equal (getpropc 'ts-settings-a-complete-fitted-settings-frame-loads-the-transmitted-seed
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-row-edge-env rst rx (ts-row-replay pins prior)))
         (steps (ts-settings-decoded-steps pins prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after (ts-row-replay pins prior) (list rst rx)))))
    (implies (and (unsigned-byte-p 128 word) (ts-settings-typed-pins-p pins prior)
                  (equal (ts-settings-captured-bytes steps) (ts-settings-wire-bytes 16 word))
                  (bitp rst) (bitp rx) (ts-settings-fields-defined-p end) (ts-settings-accepted-p end))
             (and (equal (ts-rng-observed-action end) (list :set word))
                  (equal (ts-rng-configured-words after) (acl2::ts-initial word))
                  (equal (ts-rng-current-words after) (acl2::ts-initial word))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-settings-decoder-events-match)
