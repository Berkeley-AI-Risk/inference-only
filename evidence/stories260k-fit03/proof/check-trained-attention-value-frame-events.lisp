(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vframe-every-value-sweep-prefix-holds-probabilities-head-sums-and-cache
                   'acl2::untranslated-theorem nil (w state))
         '(let ((next (ts-mp-state-at n pins prior)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (natp n) (<= n (ts-vwalk-span pos))
               (unsigned-byte-p 10 probe) (unsigned-byte-p 4 head))
   (and (equal (ts-ard-word :prob probe next) (ts-ard-word :prob probe prior))
        (equal (ts-ahead-word :sum 40 head next) (ts-ahead-word :sum 40 head prior))
        (ts-kpage-span-p v n pins prior)))))
  (equal (getpropc 'ts-vframe-every-value-sweep-prefix-retains-the-original-cached-value-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vframe-entry-p ell pos limit pins prior) (natp n) (<= n (ts-vwalk-span pos)))
  (equal (ts-kbus-original t head col inner ell (ts-mp-state-at n pins prior))
         (ts-kbus-original t head col inner ell prior))))
  (equal (getpropc 'ts-vframe-the-original-model-probabilities-and-sums-hold-at-every-value-sweep-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((from (ts-pt-end pos)) (st (ts-mp-state-at (+ from n) pins prior)))
  (implies (and (ts-pt-origin pos limit pins prior tape) (ts-nc-live-window-p (+ from (ts-vwalk-span pos)) pins prior)
        (ts-atape-prior-keys-p 7 pos 7 pos pins prior) (natp n) (<= n (ts-vwalk-span pos))
        (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos))
   (and (equal (ts-ard-word :prob (logapp 7 col head) st) (ts-pt-probability head col pos ram tape pins prior))
        (equal (ts-ahead-word :sum 40 head st) (ts-pt-denominator (1+ pos) head pos ram tape pins prior))
        (equal (ts-kbus-original t head col inner 0 st)
               (ts-kbus-original t head col inner 0 (ts-mp-state-at from pins prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-value-frame-events-match)
