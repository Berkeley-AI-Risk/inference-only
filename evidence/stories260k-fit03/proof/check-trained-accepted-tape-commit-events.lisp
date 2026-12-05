(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tape-an-accepted-step-keeps-the-original-tape-through-the-last-precommit-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start))
    (ts-tape-active-window-p (1- end) pins start))))
  (equal (getpropc 'ts-tape-the-fresh-sampled-token-fits-the-fitted-tape-word
                   'acl2::untranslated-theorem nil (w state))
         '(unsigned-byte-p 9 (car (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) tape words))))
  (equal (getpropc 'ts-tape-the-accepted-launch-preserves-the-initial-tape-and-length
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-lpos-launched-state rst rx prior)) (length (len tape)))
 (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
      (unsigned-byte-p 8 length) (equal (nth 5 regs) length)
      (ts-lpos-tape-snapshot-p 0 (1- length) prior tape))
   (and (ts-lpos-tape-snapshot-p 0 (1- length) start tape)
        (equal (svex-eval (ts-launch-word 8 "length" nil) (ts-qn-env q start)) length)))))
  (equal (getpropc 'ts-tape-an-accepted-live-step-appends-exactly-the-freshly-sampled-token
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (words (ts-history-words-from-reset history reset))
        (sample (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) tape words))
        (new-tape (append tape (list (car sample)))) (out (ts-mp-state-at end pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start)
        (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape))
   (ts-lpos-tape-snapshot-p 0 (1- (len new-tape)) out new-tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-accepted-tape-commit-events-match)
