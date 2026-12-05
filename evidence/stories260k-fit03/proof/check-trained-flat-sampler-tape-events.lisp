(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tape-the-flat-sampler-prefix-keeps-the-tape-until-commit
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p prior
         (ts-head-logit-reference-normalization pos ram tape) tape))
   (ts-tape-active-history-p (ts-fb-ticks 265281 4096 pins) (ts-mp-state-at 4096 pins prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-flat-sampler-tape-events-match)
