(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-last-live-interval
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp k) (natp n) (ts-nc-live-window-p (+ k n) pins prior))
  (ts-clearing-clock-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior))))
  (equal (getpropc 'ts-last-indexed-slot-state-is-the-original-clock-state
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-head-arithmetic-slot-state n pins prior) (ts-mp-state-at n pins prior)))
  (equal (getpropc 'ts-last-the-original-269378-clock-history-supplies-the-entire-vocabulary-and-sampling-schedule
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins)) (mass (ts-fb-ticks 2048 266240 pins))
        (draw (nth 268288 pins)) (rotate (nth 268289 pins)) (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins)))
  (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior))
    (and (ts-join-score-clocks-p clears head prior)
         (ts-join-sampling-clocks-p clears head prior mass (car draw) (cadr draw) (car rotate) (cadr rotate) product cdf)
         (equal (ts-cdf-generator-words clears head prior mass (car draw) (cadr draw)) (ts-last-observed-words pins prior))
         (equal (ts-head-arithmetic-slot-env 1023 cdf (ts-cdf-selection-entry clears head prior mass (car draw) (cadr draw) (car rotate) (cadr rotate) product)) (ts-mp-env-at 269377 pins prior))
         (equal (ts-head-arithmetic-slot-state 1024 cdf (ts-cdf-selection-entry clears head prior mass (car draw) (cadr draw) (car rotate) (cadr rotate) product)) (ts-mp-state-at 269378 pins prior))))))
  (equal (getpropc 'ts-last-one-flat-vocabulary-and-sampler-history-writes-the-trained-token-and-exact-generator-successor
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cross (ts-mp-env-at 269377 pins prior)) (after (ts-mp-state-at 269378 pins prior))
        (draw (ts-mp-state-at 268288 pins prior)) (scores (ts-head-maximum-reference-score-vector pos ram tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
  (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p prior (ts-head-logit-reference-normalization pos ram tape) tape))
    (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
       (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table (ts-last-observed-words pins prior)))
       (equal (ts-last-stored-seed after) (ts-last-stored-seed draw))))))
  (equal (getpropc 'ts-last-the-reset-and-serial-prefix-supply-the-two-draw-words-on-the-original-clock-history
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (frame (ts-row-replay prefix reset)) (to-draw (append prefix (ts-fb-ticks 268288 0 pins)))
        (words (ts-last-observed-words pins frame)))
  (implies (and (bitp first-rx) (ts-link-core-history-p to-draw reset))
    (and (equal words (ts-history-words-from-reset to-draw reset)) (ts-rng-words-p words)))))
  (equal (getpropc 'ts-last-the-serial-seed-and-trained-scores-determine-the-tape-write-and-the-next-generator-on-the-original-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (frame (ts-row-replay prefix reset)) (to-draw (append prefix (ts-fb-ticks 268288 0 pins)))
        (words (ts-history-words-from-reset to-draw reset)) (cross (ts-mp-env-at 269377 pins frame)) (after (ts-mp-state-at 269378 pins frame))
        (scores (ts-head-maximum-reference-score-vector pos ram tape)) (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
  (implies (and (bitp first-rx) (ts-link-core-history-p to-draw reset) (ts-nc-live-window-p 269378 pins frame)
       (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins frame) 0)
       (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 4096 pins frame)) 0)
       (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
       (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
       (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at 268288 pins frame)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-vocabulary-and-sampler-flat-history-events-match)
