(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lprob-the-physical-exponential-lookup-is-the-executable-probability
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lprob-entry-agrees-p pos prior ram tape) (ts-latt-point-p head col 0 pos))
   (equal (ts-probs-reference head col prior) (ts-lprob-logical head col ram tape))))
  (equal (getpropc 'ts-lprob-every-partial-fitted-head-sum-is-the-logical-probability-fold
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lprob-entry-agrees-p pos prior ram tape) (unsigned-byte-p 3 head)
               (unsigned-byte-p 7 pos) (natp n) (<= n (1+ pos)))
  (equal (ts-probs-fold n head prior) (ts-lprob-denominator n head ram tape))))
  (equal (getpropc 'ts-lprob-the-fitted-value-entry-has-the-executable-probability-and-its-positive-head-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((span (ts-probs-span pos)) (out (ts-mp-state-at span pins prior))
        (row (logapp 7 col head)))
  (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-probs-inputs-through 7 pos pos prior)
       (ts-lprob-entry-agrees-p pos prior ram tape) (ts-latt-point-p head col 0 pos))
   (and (equal (ts-ard-word :prob row out) (ts-lprob-logical head col ram tape))
        (equal (ts-ahead-word :sum 40 head out) (ts-lprob-denominator (1+ pos) head ram tape))
        (posp (ts-ahead-word :sum 40 head out))
        (unsigned-byte-p 38 (ts-ahead-word :sum 40 head out))
        (ts-resreg-state-p (ts-eprob-point 50 0 0 0 ell pos limit) (nth span pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-probability-fold-events-match)
