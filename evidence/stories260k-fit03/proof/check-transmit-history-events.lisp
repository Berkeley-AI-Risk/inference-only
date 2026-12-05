(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tx-all-ten-registers-follow-the-source-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-tx-clock-defined-p env) (equal (ts-tx-view t env) (ts-tx-model-view env))))
  (equal (getpropc 'ts-tx-decoder-supplies-the-software-packet-on-this-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
     (equal (ts-packet-model-edge-cut env) (ts-tx-decoded-packet env))))
  (equal (getpropc 'ts-tx-source-clock-is-the-executable-transmit-step
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-tx-clock-defined-p env)
     (equal (ts-tx-model-view env)
            (s14-transmit-step (ts-tx-view nil env) (ts-tx-reset env)
                       (car (ts-tx-events env)) (cadr (ts-tx-events env)) (caddr (ts-tx-events env))))))
  (equal (getpropc 'ts-tx-reset-sets-the-entire-transmitter-to-idle
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (bitp first-rx) (bitp rst) (bitp rx))
    (equal (ts-tx-view nil (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx))))
           '((0 0 0 0 0 0) (0 0 1023 0)))))
  (equal (getpropc 'ts-tx-one-clock-supplies-the-next-transmitter-and-pad
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rst (car pin)) (rx (cadr pin)) (env (ts-row-edge-env rst rx prior))
         (actual (ts-row-state-after prior pin)) (after (ts-row-edge-env next-rst next-rx actual))
         (next (ts-tx-reference-next (cons rst (ts-tx-events env)) transmitter)))
    (implies (and (bitp rst) (bitp rx) (ts-tx-clock-defined-p env) (equal transmitter (ts-tx-view nil env)))
      (and (equal (ts-tx-view nil after) next)
           (equal (svex-env-lookup "uart_tx" (mv-nth 2 (ts-machine-rise prior pin))) (s14-wire-level next))))))
  (equal (getpropc 'ts-tx-reference-supplies-every-physical-serial-bit-after-reset
                   'acl2::untranslated-theorem nil (w state))
         '(let ((start (ts-row-state-after powerup (list 0 first-rx))))
    (implies (and (bitp first-rx) (ts-tx-clock-history-p pins start))
             (equal (ts-tx-observed-wire pins start)
                    (ts-tx-reference-wire-history (ts-tx-clock-inputs pins start) '((0 0 0 0 0 0) (0 0 1023 0)))))))
  (equal (getpropc 'ts-tx-reference-supplies-the-wire-from-the-first-configured-edge
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
         (first-bit (svex-env-lookup "uart_tx" (mv-nth 2 (ts-configured-first-rise powerup fall-first row)))))
    (implies (and (acl2::s14-pu-row-p row) (ts-tx-clock-history-p pins start))
       (equal (cons first-bit (ts-tx-observed-wire pins start))
              (cons 1 (ts-tx-reference-wire-history (ts-tx-clock-inputs pins start) '((0 0 0 0 0 0) (0 0 1023 0))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-transmit-history-events-match)
