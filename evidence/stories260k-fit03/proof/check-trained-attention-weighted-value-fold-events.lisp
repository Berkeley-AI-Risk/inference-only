(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vdot-one-retirement-uses-the-entry-probability-and-value-and-the-current-accumulator
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-vmac-start head col inner pos)) (at (ts-mp-state-at k pins prior))
        (row (logapp 3 inner head)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
       (ts-vdot-input-p head col inner ell prior) (unsigned-byte-p 56 (ts-ard-word :att row at))
       (unsigned-byte-p 9 probe))
  (equal (ts-ard-word :att probe (ts-mp-state-at (+ k 8) pins prior))
   (if (equal probe row)
       (ts-vdot-signed-update (ts-ard-word :att row at)
         (ts-ard-word :prob (logapp 7 col head) prior) (ts-kbus-original t head col inner ell prior))
       (ts-ard-word :att probe at))))))
  (equal (getpropc 'ts-vdot-after-every-scheduled-weighted-product-the-entire-attention-bank-matches-its-original-operands
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-vmac-start head col inner pos)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
      (ts-vdot-inputs-through head col inner ell pos prior))
   (ts-vdot-state-matches 512 (+ k 8) pos ell pins prior))))
  (equal (getpropc 'ts-vdot-at-normalization-entry-every-weighted-value-fold-matches-the-fitted-attention-ram
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((span (ts-vwalk-span pos)) (next (ts-mp-state-at span pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (unsigned-byte-p 9 probe)
                (ts-vdot-inputs-through 7 pos 7 ell pos prior))
   (and (ts-resreg-state-p (ts-vwalk-point 52 0 0 0 0 ell pos limit) (nth span pins) next)
        (equal (ts-ard-word :att probe next)
          (if (< probe 64) (ts-vdot-fold (1+ pos) (logtail 3 probe) (loghead 3 probe) ell prior)
            (ts-ard-word :att probe prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-weighted-value-fold-events-match)
