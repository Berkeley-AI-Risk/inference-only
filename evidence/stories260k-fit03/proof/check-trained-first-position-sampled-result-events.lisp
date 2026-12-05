(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lpos0-first-token-and-generator-successor-follow-from-the-original-tape-and-pin-history
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (entry (ts-row-replay prefix reset))
        (history (append prefix (ts-fb-ticks (ts-lpos0-draw-clock) 0 pins)))
        (rom (acl2::stories260k-fixed-rom)) (model (acl2::tp-run-plan (acl2::tp-position 0) ram rom tape))
        (scores (ts-head-maximum-reference-score-vector 0 model tape))
        (table (car (car (acl2::tp-get :exp rom))))
        (words (ts-history-words-from-reset history reset))
        (commit (ts-mp-env-at (1- (ts-lpos0-commit-clock)) pins entry))
        (after (ts-mp-state-at (ts-lpos0-commit-clock) pins entry)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
      (ts-lpos0-tape-p 0 pins entry tape) (ts-nc-live-window-p (ts-lpos0-commit-clock) pins entry)
      (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at (ts-lpos0-phase-clock) pins entry)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) commit) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") commit) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) commit) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
        (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at (ts-lpos0-draw-clock) pins entry)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-first-position-sampled-result-events-match)
