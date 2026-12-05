(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-probs-after-every-causal-score-the-probability-matrix-and-sums-agree-with-the-entry-scores
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
               (ts-probs-inputs-through head col pos prior))
   (ts-probs-end-of-cell head col ell pos limit pins prior)))
  (equal (getpropc 'ts-probs-at-value-sweep-entry-every-causal-probability-and-each-head-sum-match-the-entry-scores
                   'acl2::untranslated-theorem nil (w state))
         '(let ((next (ts-mp-state-at (ts-probs-span pos) pins prior)))
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-probs-inputs-through 7 pos pos prior)
         (unsigned-byte-p 10 probe) (unsigned-byte-p 4 head-probe))
  (and (ts-resreg-state-p (ts-eprob-point 50 0 0 0 ell pos limit) (nth (ts-probs-span pos) pins) next)
    (equal (ts-ard-word :score probe next) (ts-ard-word :score probe prior))
    (equal (ts-ard-word :prob probe next) (if (<= (loghead 7 probe) pos)
       (ts-probs-reference (logtail 7 probe) (loghead 7 probe) prior) (ts-ard-word :prob probe prior)))
    (equal (ts-ahead-word :max 48 head-probe next) (ts-ahead-word :max 48 head-probe prior))
    (equal (ts-ahead-word :sum 40 head-probe next) (if (< head-probe 8) (ts-probs-fold (1+ pos) head-probe prior)
       (ts-ahead-word :sum 40 head-probe prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-probability-and-sum-sweep-events-match)
