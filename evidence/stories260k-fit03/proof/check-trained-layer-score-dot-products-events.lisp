(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-latt-all-trained-score-operands-are-binary
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-latt-score-inputs-agree-p ell pos prior ram tape) (unsigned-byte-p 7 pos))
   (ts-adot-inputs-through 7 pos 7 ell pos prior)))
  (equal (getpropc 'ts-latt-the-fitted-score-matrix-matches-the-executable-dot-products
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((out (ts-mp-state-at (ts-awalk-span pos) pins prior)) (rom (acl2::stories260k-fixed-rom))
        (dot (acl2::s14-dot-scan (acl2::s14-score-terms 8 0 head col ell ram rom tape) 0)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior)
               (ts-latt-score-inputs-agree-p ell pos prior ram tape) (ts-latt-point-p head col 0 pos))
   (equal (ts-aframe-score head col out) (loghead 40 dot)))))
  (equal (getpropc 'ts-latt-the-score-traversal-initializes-all-head-maxima-and-sums-in-every-layer
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at (ts-awalk-span pos) pins prior)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (unsigned-byte-p 3 head))
  (and (equal (ts-ahead-word :max 48 head out) (ts-ahinit-value :max))
       (equal (ts-ahead-word :sum 40 head out) 0)
       (ts-resreg-state-p (ts-awalk-point 44 0 0 0 0 ell pos limit) (nth (ts-awalk-span pos) pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-score-dot-products-events-match)
