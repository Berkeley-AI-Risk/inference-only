(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kfinal-from-vocabulary-start-through-sampled-commit-the-cache-is-unchanged
                   'acl2::untranslated-theorem nil (w state))
         '(let ((select (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
 (implies (and (booleanp v) (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                                     product-pins cdf-pins pos ram tape))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state 1024 cdf-pins select))
          (ts-kbus-original v head col inner ell (ts-row-replay clears frame))))))
  (equal (getpropc 'ts-kfinal-the-flat-post-clear-trace-retains-the-cache-at-the-commit
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p
         prior (ts-head-logit-reference-normalization pos ram tape) tape)
      (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 269378 pins prior))
          (ts-kbus-original v head col inner ell (ts-mp-state-at 4096 pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-flat-sampled-commit-cache-events-match)
