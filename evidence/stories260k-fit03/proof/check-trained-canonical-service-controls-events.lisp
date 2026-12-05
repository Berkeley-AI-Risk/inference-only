(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-service-an-accepted-live-step-establishes-the-pre-scoring-control-history
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (history (ts-fb-ticks score 0 pins)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-nc-live-window-p end pins start))
   (and (ts-lpos-request-precursor-p rst rx prior regs cached pins)
        (ts-exp-contacts-p history start)))))
  (equal (getpropc 'ts-service-an-accepted-live-step-keeps-serial-controls-defined-through-commit
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-nc-live-window-p end pins start))
    (ts-link-core-history-p (cons (list rst rx) (ts-fb-ticks end 0 pins)) prior))))
  (equal (getpropc 'ts-service-the-parser-needs-only-core-idleness-and-the-completion-marker
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((idle (ts-service-core-idle-p busy phase))
        (complete (ts-service-core-completion-p phase row))
        (old (ts-parser-edge-spec index op low high rx crc age length cached status
                           valid sending busy rst phase row))
        (new (ts-parser-edge-spec index op low high rx crc age length cached status
                           valid sending (if idle 0 1) rst (if complete 9 0) (if complete 511 0))))
   (equal old new)))
  (equal (getpropc 'ts-service-the-protocol-step-uses-only-idleness-the-completion-marker-and-its-token
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-service-binary-parser-inputs-p row (nth 6 receiver) regs transmitter)
   (equal (ts-link-software-state-after (ts-service-canonical-core-row row) receiver regs transmitter)
          (ts-link-software-state-after row receiver regs transmitter))))
  (equal (getpropc 'ts-service-a-qualified-fitted-edge-matches-the-canonical-protocol-step
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rst (caar pins)) (rx (cadar pins))
        (env (ts-row-edge-env rst rx prior))
        (row (ts-service-canonical-core-row (ts-link-core-row rst rx env)))
        (next (ts-link-software-state-after row receiver regs transmitter)))
   (implies (and (consp pins) (ts-link-core-history-p pins prior)
                 (ts-link-agreement-p pins prior receiver regs transmitter))
     (and (ts-link-agreement-p (cdr pins) (ts-row-state-after prior (car pins)) (car next) (cadr next) (caddr next))
          (equal (ts-tx-pad-sample prior (car pins)) (s14-wire-level (caddr next)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-canonical-service-controls-events-match)
