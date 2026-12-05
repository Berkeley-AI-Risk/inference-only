(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lcache-the-layer-copy-writes-the-current-trained-cache-page-and-holds-every-other-cache-bit
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
   (equal (ts-kcell-bit v b p probe (ts-mp-state-at 109456 pins prior))
    (if (ts-kwalk-page-p b probe ell pos)
        (4vec-part-select p 1 (ts-lcache-model-word (if v :v :k) (loghead 5 probe) ell pos ram tape))
        (ts-kcell-bit v b p probe (ts-mp-state-at 108944 pins prior))))))
  (equal (getpropc 'ts-lcache-the-layer-reaches-attention-with-its-trained-residual-and-controller
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 109456 pins prior)) (model (ts-fj-layer-state 15 ell pos ram tape)))
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
   (and (ts-ref-x-ram-agrees-p out model tape)
        (ts-resreg-state-p (list 1 0 40 0 0 0 0 ell pos limit) (nth 109456 pins) out)))))
  (equal (getpropc 'ts-lcache-the-layer-reaches-attention-with-its-trained-rotated-query-vector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (unsigned-byte-p 6 row))
  (equal (ts-fr-word :q row (ts-mp-state-at 109456 pins prior)) (ts-lcache-model-word :q row ell pos ram tape))))
  (equal (getpropc 'ts-lcache-the-layer-enters-attention-with-the-trained-key-and-value-on-its-current-page
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((row (ts-krd-row head inner)) (word (ts-lcache-model-word (if v :v :k) row ell pos ram tape)))
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (booleanp v)
    (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
   (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 109456 pins prior))
      (if (equal col pos) (loghead 16 word)
          (ts-kbus-original v head col inner ell (ts-mp-state-at 108944 pins prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-front-through-cache-events-match)
