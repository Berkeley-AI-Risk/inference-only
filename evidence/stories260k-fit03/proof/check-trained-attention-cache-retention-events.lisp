(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kframe-the-complete-fitted-attention-span-preserves-every-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-latt-from-score-p ell pos limit pins prior ram tape) (booleanp v))
  (equal (ts-kbus-original v head col inner cache-layer (ts-mp-state-at (ts-latt-clock-span pos) pins prior)) (ts-kbus-original v head col inner cache-layer prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-cache-retention-events-match)
