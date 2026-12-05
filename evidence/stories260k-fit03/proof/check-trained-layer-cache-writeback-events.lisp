(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kframe-the-complete-fitted-layer-updates-only-its-current-layer-and-position-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape) (booleanp v)
               (unsigned-byte-p 3 cache-layer) (< cache-layer 5) (unsigned-byte-p 7 cache-col)
               (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (equal (ts-kbus-original v head cache-col inner cache-layer (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))
   (if (and (equal ell cache-layer) (equal pos cache-col))
     (loghead 16 (ts-rmodel-read (if v :v :k) (ts-krd-row head inner) (ts-fj-layer-state 15 ell pos ram tape) tape))
     (ts-kbus-original v head cache-col inner cache-layer prior)))))
  (equal (getpropc 'ts-kframe-the-complete-trained-layer-extends-the-computed-cache-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((out (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))
        (new (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
                (ts-kframe-cache-prefix-agrees-p pos ell prior ram tape))
     (ts-kframe-cache-prefix-agrees-p pos (1+ ell) out new tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-cache-writeback-events-match)
