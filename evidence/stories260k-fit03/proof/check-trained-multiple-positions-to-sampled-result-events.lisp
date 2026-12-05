(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lpos-every-fitted-position-prefix-delivers-the-next-tape-entry-and-executable-cache
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-lpos-prefix-clock pos n)) (next (+ pos n)))
 (implies (and (natp n) (natp pos) (<= next limit) (unsigned-byte-p 7 limit)
       (ts-lpos-tape-p pos limit pins prior ram tape)
       (ts-lpos-tape-words-p (1+ n) pos pins prior tape)
       (ts-nc-live-window-p (+ k 520) pins prior))
   (ts-lpos-tape-p next limit (nthcdr k pins) (ts-mp-state-at k pins prior)
     (ts-lpos-model-prefix n pos ram tape) tape))))
  (equal (getpropc 'ts-lpos-the-terminal-position-writes-its-executable-sampled-token-and-generator-successor
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (entry (ts-row-replay prefix reset))
        (history (append prefix (ts-fb-ticks (ts-lpos-draw-clock pos) 0 pins)))
        (rom (acl2::stories260k-fixed-rom)) (model (ts-lpos-model-output pos ram tape))
        (scores (ts-head-maximum-reference-score-vector pos model tape))
        (table (car (car (acl2::tp-get :exp rom))))
        (words (ts-history-words-from-reset history reset))
        (commit (ts-mp-env-at (1- (ts-lpos-commit-clock pos)) pins entry))
        (after (ts-mp-state-at (ts-lpos-commit-clock pos) pins entry)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
      (ts-lpos-tape-p pos pos pins entry ram tape) (ts-nc-live-window-p (ts-lpos-commit-clock pos) pins entry)
      (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at (ts-lpos-phase-clock pos) pins entry)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) commit) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") commit) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) commit) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
        (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at (ts-lpos-draw-clock pos) pins entry)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-multiple-positions-to-sampled-result-events-match)
