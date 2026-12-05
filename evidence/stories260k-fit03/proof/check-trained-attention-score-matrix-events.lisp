(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-adot-after-every-scheduled-score-product-the-entire-physical-score-memory-matches-its-original-operands
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-aslot-start head col inner pos)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-aslot-dot-p head col inner ell pos limit)
      (ts-adot-inputs-through head col inner ell pos prior))
   (ts-adot-state-matches 1024 (+ k 8) pos ell pins prior))))
  (equal (getpropc 'ts-adot-score-scaling-starts-with-all-eight-component-dot-products-and-all-other-rows-preserved
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-aslot-entry-p ell pos limit pins prior) (unsigned-byte-p 10 probe) (ts-adot-inputs-through 7 pos 7 ell pos prior))
   (equal (ts-ard-word :score probe (ts-mp-state-at (ts-awalk-span pos) pins prior))
          (if (<= (loghead 7 probe) pos) (ts-adot-fold 8 (logtail 7 probe) (loghead 7 probe) ell prior) (ts-ard-word :score probe prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-score-matrix-events-match)
