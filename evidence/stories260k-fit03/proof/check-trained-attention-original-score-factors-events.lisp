(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-aframe-every-score-loop-prefix-preserves-the-original-projections-and-excludes-every-cache-write
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-aslot-entry-p ell pos limit pins prior) (natp n) (<= n (ts-awalk-span pos)) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (and (equal (ts-fr-word bank probe (ts-mp-state-at n pins prior)) (ts-fr-word bank probe prior))
         (ts-kpage-span-p v n pins prior))))
  (equal (getpropc 'ts-aframe-every-score-loop-prefix-retains-the-original-key-and-value-cache-words
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-aslot-entry-p ell pos limit pins prior) (natp n) (<= n (ts-awalk-span pos)) (booleanp v))
    (equal (ts-kbus-original v head col inner ell (ts-mp-state-at n pins prior)) (ts-kbus-original v head col inner ell prior))))
  (equal (getpropc 'ts-aframe-the-trained-tape-supplies-every-rotated-query-and-same-history-cache-factor
                   'acl2::untranslated-theorem nil (w state))
         '(let ((st (ts-mp-state-at (+ 109976 n) pins prior)) (row (logapp 3 inner head)))
 (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 (ts-awalk-span pos)) pins prior)
     (natp n) (<= n (ts-awalk-span pos)) (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (unsigned-byte-p 3 inner) (booleanp v))
    (and (equal (ts-fr-word :q row st) (ts-kwalk-model-word :q row pos ram tape))
         (equal (ts-kbus-original v head col inner 0 st) (ts-kpage-reference v head col inner pos ram tape pins prior))))))
  (equal (getpropc 'ts-aframe-the-causal-score-update-uses-the-two-unchanged-factors-from-attention-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-aslot-start head col inner pos)) (st (ts-mp-state-at k pins prior)) (q (ts-aframe-query head inner prior))
        (key (ts-kbus-original nil head col inner ell prior)) (acc (ts-aframe-score head col st)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-aslot-dot-p head col inner ell pos limit) (unsigned-byte-p 10 probe)
               (unsigned-byte-p 40 q) (unsigned-byte-p 16 key) (unsigned-byte-p 40 acc))
    (equal (ts-ard-word :score probe (ts-mp-state-at (+ k 8) pins prior))
       (if (equal (logapp 7 col head) probe) (ts-aframe-signed-update acc q key) (ts-ard-word :score probe st))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-original-score-factors-events-match)
