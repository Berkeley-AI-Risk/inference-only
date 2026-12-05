(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rspan-every-cell-outside-the-pair-is-unchanged-through-all-304-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (ts-rspan-outside-p bank row observed probe)
    (member-equal observed *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-rpair-word bank row 304 observed probe pins prior) (ts-rpair-word bank row 0 observed probe pins prior))))
  (equal (getpropc 'ts-rspan-a-pair-reads-its-two-original-cells-after-all-earlier-rotations
                   'acl2::untranslated-theorem nil (w state))
         '(let ((b (ts-rspan-bank want)) (index (ts-rspan-index want parity)))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (natp n) (<= n want) (natp want) (< want 48) (bitp parity))
    (equal (ts-rspan-cell n b index pins prior) (ts-rspan-cell 0 b index pins prior)))))
  (equal (getpropc 'ts-rspan-all-96-query-and-key-cells-at-cache-entry-are-rotations-of-the-original-projections
                   'acl2::untranslated-theorem nil (w state))
         '(let ((b (ts-rspan-bank want)) (probe (ts-rspan-index want parity)))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (natp want) (< want 48) (bitp parity) (ts-rspan-inputs-p want pins prior))
    (equal (ts-fr-word b probe (ts-mp-state-at 14592 pins prior)) (ts-rspan-original-result want parity pos pins prior ram tape)))))
  (equal (getpropc 'ts-rspan-all-value-and-activation-cells-survive-the-complete-rotation
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 14592 pins prior)))
 (implies (ts-rkeep-rotation-p ell pos limit pins prior)
  (and (implies (unsigned-byte-p 6 probe)
        (and (equal (ts-x-word probe out) (ts-x-word probe prior)) (equal (ts-head-activation-column-word probe out) (ts-head-activation-column-word probe prior))))
       (implies (unsigned-byte-p 9 probe) (equal (ts-fr-word :v probe out) (ts-fr-word :v probe prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-frame-through-cache-entry-events-match)
