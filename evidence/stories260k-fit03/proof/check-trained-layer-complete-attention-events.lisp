(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-latt-the-complete-fitted-attention-clock-span-reaches-the-executable-projection-lane
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((n (ts-latt-clock-span pos)) (out (ts-mp-state-at n pins prior)))
  (implies (and (ts-latt-from-score-p ell pos limit pins prior ram tape)
                (ts-latt-reference-sums-zero-p ram tape) (unsigned-byte-p 6 column))
   (and (ts-pair-source-agrees-p 55 column out (ts-latt-reference-attention-output ell pos ram tape) tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth n pins) out)))))
  (equal (getpropc 'ts-latt-the-complete-fitted-attention-span-keeps-every-original-residual-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-latt-from-score-p ell pos limit pins prior ram tape) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-mp-state-at (ts-latt-clock-span pos) pins prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-latt-the-complete-fitted-attention-span-delivers-the-reference-residual-and-the-whole-projection-vector
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at (ts-latt-clock-span pos) pins prior))
       (model (ts-latt-reference-attention-output ell pos ram tape)))
 (implies (and (ts-latt-from-score-p ell pos limit pins prior ram tape) (ts-latt-reference-sums-zero-p ram tape)
                (ts-ref-x-ram-agrees-p prior ram tape))
   (and (ts-ref-x-ram-agrees-p out model tape) (ts-src-input-vector-agrees-p 55 out model tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth (ts-latt-clock-span pos) pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-complete-attention-events-match)
