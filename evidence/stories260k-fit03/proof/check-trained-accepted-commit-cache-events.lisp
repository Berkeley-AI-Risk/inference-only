(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kfinal-the-live-accepted-request-supplies-uart-controls-until-the-draw
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (draw (ts-lpos-request-draw-clock cached limit)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
         (ts-lpos-request-precursor-p rst rx prior regs cached pins)
         (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (ts-link-core-history-p (cons (list rst rx) (ts-fb-ticks draw 0 pins)) prior))))
  (equal (getpropc 'ts-kfinal-an-accepted-live-step-delivers-the-full-executable-cache-at-commit
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit))
        (out (ts-mp-state-at end pins start)))
 (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
       (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p end pins start))
    (ts-kframe-cache-prefix-agrees-p (len tape) 0 out (ts-lpos-model-prefix (len tape) 0 nil tape) tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-accepted-commit-cache-events-match)
