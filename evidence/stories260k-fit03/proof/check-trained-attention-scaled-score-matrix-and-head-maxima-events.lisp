(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-grid-after-each-causal-score-the-entire-scaled-score-memory-and-all-head-maxima-match-the-original-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-cell-start head col pos)) (r (ts-grid-rank head col pos)))
 (implies (and (ts-cell-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
               (ts-grid-inputs-through head col pos prior))
  (ts-grid-match (1+ r) pos (ts-mp-state-at (+ k 144) pins prior) prior))))
  (equal (getpropc 'ts-grid-at-exponential-entry-every-causal-score-is-scaled-and-each-head-holds-the-folded-maximum
                   'acl2::untranslated-theorem nil (w state))
         '(let ((next (ts-mp-state-at (ts-scale-span pos) pins prior)) (old (ts-ard-word :score probe prior)))
 (implies (and (ts-cell-loop-p ell pos limit pins prior) (ts-grid-inputs-through 7 pos pos prior)
               (unsigned-byte-p 10 probe) (unsigned-byte-p 4 hprobe))
  (and (equal (ts-ard-word :score probe next) (if (<= (loghead 7 probe) pos) (ts-scw-scaled old) old))
       (equal (ts-ahead-word :max 48 hprobe next) (if (< hprobe 8) (ts-grid-max-fold (1+ pos) hprobe prior) (ts-ahead-word :max 48 hprobe prior)))
       (equal (ts-ahead-word :sum 40 hprobe next) (ts-ahead-word :sum 40 hprobe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-scaled-score-matrix-and-head-maxima-events-match)
