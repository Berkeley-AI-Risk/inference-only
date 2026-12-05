(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vinit-the-complete-512-clock-clear-initializes-all-64-attention-values
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vinit-entry-p ell pos limit pins prior) (unsigned-byte-p 9 probe))
  (equal (ts-ard-word :att probe (ts-mp-state-at 512 pins prior))
         (if (< probe 64) 0 (ts-ard-word :att probe prior)))))
  (equal (getpropc 'ts-vinit-the-512-clock-clear-reaches-the-first-weighted-value-mac
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-vinit-entry-p ell pos limit pins prior)
   (ts-resreg-state-p (ts-vwalk-point 51 0 0 0 0 ell pos limit)
        (nth 512 pins) (ts-mp-state-at 512 pins prior))))
  (equal (getpropc 'ts-vinit-the-trained-tape-reaches-the-weighted-value-loop-with-64-cleared-words
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((from (ts-pt-end pos)) (end (+ from 512)))
  (implies (and (ts-pt-origin pos limit pins prior tape) (ts-nc-live-window-p end pins prior)
       (ts-atape-prior-keys-p 7 pos 7 pos pins prior) (unsigned-byte-p 9 probe))
   (and (ts-resreg-state-p (ts-vwalk-point 51 0 0 0 0 0 pos limit) (nth end pins) (ts-mp-state-at end pins prior))
        (equal (ts-ard-word :att probe (ts-mp-state-at end pins prior))
         (if (< probe 64) 0 (ts-ard-word :att probe (ts-mp-state-at from pins prior))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-value-clear-sweep-events-match)
