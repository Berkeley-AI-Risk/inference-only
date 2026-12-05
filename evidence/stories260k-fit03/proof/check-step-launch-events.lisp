(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-launch-idle-fault-invariant-is-preserved-physically
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-launch-idle-fault-free-p env)) (ts-launch-idle-fault-free-p after))))
  (equal (getpropc 'ts-launch-reference-receiver-and-parser-decide-when-to-start
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (rec (s14-fitted-receiver-view prior)))
    (implies (and (bitp rst) (s14-rxp rec))
       (iff (ts-launch-physical-accepts-p env)
            (ts-launch-packet-p (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode rec)) (ts-packet-model-state nil env))))))
  (equal (getpropc 'ts-launch-accepted-step-establishes-all-ten-core-cursor-values
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (cache (svex-eval (ts-launch-word 7 "cached" nil) before)) (length (svex-eval (ts-settings-port 8 "length") before)))
    (implies (and (bitp rst) (bitp rx) (ts-parser-registers-defined-p nil before) (ts-parser-interface-defined-p before)
                  (ts-launch-physical-accepts-p before) (unsigned-byte-p 7 cache))
             (equal (ts-launch-cursor after) (list 1 (svex-eval (ts-head-clock-field :fault) before) 0 0 0 0 0 0 cache (loghead 7 (1- length)))))))
  (equal (getpropc 'ts-launch-idle-core-busy-bit-is-exactly-the-software-step-decision
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (receiver (s14-fitted-receiver-view prior)) (packet (ts-packet-control-row rst rx before)))
    (implies (and (bitp rst) (bitp rx) (s14-rxp receiver) (ts-parser-registers-defined-p nil before)
                  (ts-parser-interface-defined-p before) (equal (svex-eval (ts-control-core-busy-form) before) 0))
       (equal (svex-eval (ts-control-core-busy-form) after)
              (if (ts-launch-packet-p packet (nth 6 (s14-rx-decode receiver)) (ts-packet-model-state nil before)) 1 0)))))
  (equal (getpropc 'ts-launch-decoded-command-drives-the-cache-register-on-the-real-edge
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((p (car pins)) (rst (car p)) (rx (cadr p)) (env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior p)))
         (packet (ts-link-packet-row (ts-link-core-row rst rx env) transmitter)))
    (implies (and (consp pins) (ts-link-core-history-p pins prior) (ts-launch-agreement pins prior receiver regs transmitter cached))
       (equal (svex-eval (ts-launch-word 7 "cached" nil) after) (ts-launch-cache-after-packet packet receiver regs cached)))))
  (equal (getpropc 'ts-launch-the-decoded-step-enters-the-first-model-instruction
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((p (car pins)) (rst (car p)) (rx (cadr p)) (before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior p)))
         (packet (ts-link-packet-row (ts-link-core-row rst rx before) transmitter)))
    (implies (and (consp pins) (ts-link-core-history-p pins prior) (ts-launch-agreement pins prior receiver regs transmitter cached))
             (ts-launch-edge-matches-p packet receiver regs cached before after))))
  (equal (getpropc 'ts-launch-every-decoded-step-starts-at-the-cache-boundary-after-reset
                   'acl2::untranslated-theorem nil (w state))
         '(let ((start (ts-row-state-after powerup (list 0 first-rx))))
    (implies (and (bitp first-rx) (ts-link-core-history-p pins start))
             (ts-launch-history-matches-p pins start (acl2::tp-rx-reset) '(0 0 0 0 0 0 0) '((0 0 0 0 0 0) (0 0 1023 0)) 0))))
  (equal (getpropc 'ts-launch-configured-first-clock-establishes-the-step-entry-contract
                   'acl2::untranslated-theorem nil (w state))
         '(let ((start (mv-nth 0 (ts-configured-first-rise powerup fall-first row))))
    (implies (and (acl2::s14-pu-row-p row) (ts-link-core-history-p pins start))
             (ts-launch-history-matches-p pins start (acl2::tp-rx-reset) '(0 0 0 0 0 0 0) '((0 0 0 0 0 0) (0 0 1023 0)) 0))))))

(in-package "ACL2")
(value-triple :sampled-fitted-step-launch-events-match)
