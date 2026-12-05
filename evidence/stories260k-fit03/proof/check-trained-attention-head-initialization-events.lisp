(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ahinit-the-signed-maximum-sentinel-and-zero-sum-reach-the-independent-physical-store-data
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank '(:max :sum)) (ts-ahinit-window bank 8 pins prior))
  (equal (ts-ahead-data bank (ts-ahead-width bank) (ts-mp-env-at 7 pins prior)) (ts-ahinit-value bank))))
  (equal (getpropc 'ts-ahinit-each-head-receives-the-specified-initial-value-on-its-own-store-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank '(:max :sum)) (unsigned-byte-p 3 head) (ts-aslot-entry-p ell pos limit pins prior))
   (equal (ts-ahead-data bank (ts-ahead-width bank) (ts-mp-env-at (ts-ahinit-store bank head) pins prior)) (ts-ahinit-value bank))))
  (equal (getpropc 'ts-ahinit-every-clock-of-the-score-traversal-preserves-each-maximum-or-sum-until-its-one-initializing-write
                   'acl2::untranslated-theorem nil (w state))
         '(let ((width (ts-ahead-width bank)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe) (natp n) (<= n (ts-awalk-span pos)))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at n pins prior))
          (if (ts-ahinit-done bank n probe) (ts-ahinit-value bank) (ts-ahead-word bank width probe prior))))))
  (equal (getpropc 'ts-ahinit-the-trained-tape-reaches-score-scaling-with-all-eight-maximum-sentinels-and-zero-sums
                   'acl2::untranslated-theorem nil (w state))
         '(let ((n (ts-awalk-span pos)) (width (ts-ahead-width bank)))
 (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 n) pins prior)
     (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at (+ 109976 n) pins prior))
        (if (unsigned-byte-p 3 probe) (ts-ahinit-value bank) (ts-ahead-word bank width probe (ts-mp-state-at 109976 pins prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-head-initialization-events-match)
