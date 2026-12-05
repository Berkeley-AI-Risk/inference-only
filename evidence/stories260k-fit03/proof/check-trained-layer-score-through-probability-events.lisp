(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lprob-the-scaling-clock-history-reaches-the-original-fitted-probability-loop
                   'acl2::untranslated-theorem nil (w state))
         '(let ((n (ts-lprob-scale-span pos)))
 (implies (ts-lprob-layer-origin-p ell pos limit pins prior ram tape)
   (ts-probs-loop-p ell pos limit (nthcdr n pins) (ts-mp-state-at n pins prior)))))
  (equal (getpropc 'ts-lprob-the-scaling-clock-history-establishes-the-reference-probability-inputs
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((n (ts-lprob-scale-span pos)) (out (ts-mp-state-at n pins prior))
        (reference (ts-lscale-reference-after ell pos ram tape)))
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-lprob-initial-reference-heads-p ram tape))
    (ts-lprob-entry-agrees-p pos out reference tape))))
  (equal (getpropc 'ts-lprob-the-complete-score-and-probability-prefix-supplies-the-executable-value-inputs
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-lprob-layer-span pos)) (out (ts-mp-state-at end pins prior))
        (logical (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lprob-layer-origin-p ell pos limit pins prior ram tape) (ts-lprob-initial-reference-heads-p ram tape)
           (ts-lprob-values-agree-p ell pos prior ram tape))
    (ts-lvalue-entry-agrees-p ell pos out logical tape))))
  (equal (getpropc 'ts-lprob-the-complete-score-and-probability-prefix-delivers-the-controller-and-preserves-the-residual
                   'acl2::untranslated-theorem nil (w state))
         '(let ((end (ts-lprob-layer-span pos)))
  (implies (and (ts-lprob-layer-origin-p ell pos limit pins prior ram tape) (ts-lprob-initial-reference-heads-p ram tape))
   (and (ts-resreg-state-p (ts-eprob-point 50 0 0 0 ell pos limit) (nth end pins) (ts-mp-state-at end pins prior))
        (implies (unsigned-byte-p 6 probe)
         (equal (ts-x-word probe (ts-mp-state-at end pins prior)) (ts-x-word probe prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-score-through-probability-events-match)
