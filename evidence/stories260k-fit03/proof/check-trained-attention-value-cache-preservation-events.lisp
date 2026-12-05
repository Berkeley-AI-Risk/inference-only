(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vtk-score-scaling-and-maximum-selection-retain-every-original-value-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vtk-scale-entry-p ell pos limit pins prior) (natp n) (<= n (ts-scale-span pos)))
  (equal (ts-kbus-original t head col inner ell (ts-mp-state-at n pins prior))
         (ts-kbus-original t head col inner ell prior))))
  (equal (getpropc 'ts-vtk-all-24-clocks-of-a-probability-cell-preserve-every-value-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
  (equal (ts-kbus-original t h j x ell (ts-mp-state-at 24 pins prior))
         (ts-kbus-original t h j x ell prior))))
  (equal (getpropc 'ts-vtk-the-probability-sweep-retains-every-original-value-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-probs-inputs-through 7 pos pos prior))
   (equal (ts-kbus-original t h j x ell (ts-mp-state-at (ts-probs-span pos) pins prior))
          (ts-kbus-original t h j x ell prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-value-cache-preservation-events-match)
