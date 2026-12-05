(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kframe-the-108944-trained-layer-clocks-before-cache-copy-preserve-every-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lfront-to-rotation-p layer pos limit pins prior ram tape) (booleanp v))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 108944 pins prior))
         (ts-kbus-original v head col inner ell prior))))
  (equal (getpropc 'ts-kframe-the-executable-earlier-pages-at-layer-entry-suffice-for-the-trained-cache-copy
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape)
               (ts-kframe-layer-entry-cache-agrees-p ell pos prior ram tape))
   (ts-lcache-initial-pages-p ell pos limit pins prior ram tape)))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-cache-retention-before-copy-events-match)
