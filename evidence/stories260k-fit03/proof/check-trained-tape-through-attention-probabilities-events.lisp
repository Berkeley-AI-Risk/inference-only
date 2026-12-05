(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators
                   'acl2::untranslated-theorem nil (w state))
         '(let ((end (ts-pt-end pos)) (row (logapp 7 col head))
       (mass (ts-pt-probability head col pos ram tape pins prior)) (den (ts-pt-denominator (1+ pos) head pos ram tape pins prior)))
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
       (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos))
    (and (ts-resreg-state-p (ts-eprob-point 50 0 0 0 0 pos limit) (nth end pins) (ts-mp-state-at end pins prior))
         (equal (ts-ard-word :prob row (ts-mp-state-at end pins prior)) mass)
         (equal (ts-ahead-word :sum 40 head (ts-mp-state-at end pins prior)) den)
         (unsigned-byte-p 31 mass) (posp mass) (posp den) (unsigned-byte-p 38 den)))))
  (equal (getpropc 'ts-pt-all-eight-heads-store-exact-unit-mass-at-the-first-token
                   'acl2::untranslated-theorem nil (w state))
         '(let ((state (ts-mp-state-at 112024 pins prior)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 3 head))
    (and (ts-resreg-state-p (ts-eprob-point 50 0 0 0 0 0 limit) (nth 112024 pins) state)
         (equal (ts-ard-word :prob (logapp 7 0 head) state) 1073741824)
         (equal (ts-ahead-word :sum 40 head state) 1073741824)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-tape-through-attention-probabilities-events-match)
