(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lpos-the-sampled-request-has-the-modeled-scoring-deadline
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
  (equal (ts-lpos-request-before-scoring-clock cached limit) (ts-deadline-clocks cached limit))))
  (equal (getpropc 'ts-lpos-the-request-clock-is-positive
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (posp (ts-lpos-request-before-scoring-clock cached limit))))
  (equal (getpropc 'ts-lpos-the-sampled-clock-prefix-stays-before-scoring
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (ts-run-before-head-p (ts-run-initial cached limit) (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins))))
  (equal (getpropc 'ts-lpos-the-accepted-step-derives-all-pre-scoring-control-from-the-engine-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (clock (ts-lpos-request-before-scoring-clock cached limit))
        (history (ts-fb-ticks clock 0 pins)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-iter-contacts-p history start))
   (ts-lpos-request-precursor-p rst rx prior regs cached pins))))
  (equal (getpropc 'ts-lpos-an-accepted-live-step-with-ready-engine-contacts-commits-the-fresh-sample
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit)) (rom (acl2::stories260k-fixed-rom))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (words (ts-history-words-from-reset history reset))
        (last-edge (ts-mp-env-at (1- end) pins start)) (out (ts-mp-state-at end pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-iter-contacts-p (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins) start)
        (ts-nc-live-window-p end pins start))
   (and (equal (svex-eval (ts-cdf-commit-form) last-edge) 1)
        (equal (svex-eval (ts-lpos-tape-write-contact) last-edge) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) last-edge) (ts-last-stored-generator out))
               (acl2::ts-fresh-sample rom tape words))
        (equal (ts-last-stored-seed out)
               (ts-last-stored-seed (ts-mp-state-at (ts-lpos-request-draw-clock cached limit) pins start)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-accepted-step-exact-clock-events-match)
