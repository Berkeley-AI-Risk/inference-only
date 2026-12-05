(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vwalk-each-live-clock-visits-the-required-value-row
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-vwalk-at n start)) (from (ts-vwalk-rank start)) (span (ts-vwalk-span pos)))
  (implies (and (ts-vwalk-running-p start ell pos limit) (natp n) (<= (+ from n) span)
       (ts-resreg-state-p start (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (and (ts-resreg-state-p s (nth n pins) (ts-mp-state-at n pins prior))
        (equal (ts-vwalk-rank s) (+ from n))
        (if (equal (+ from n) span) (equal s (ts-vwalk-point 52 0 0 0 0 ell pos limit)) (ts-vwalk-running-p s ell pos limit))))))
  (equal (getpropc 'ts-vwalk-all-value-sums-reach-normalization-after-the-exact-scheduled-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let ((n (ts-vwalk-span pos)))
  (implies (and (ts-rwalk-domain ell pos limit)
                (ts-resreg-state-p (ts-vwalk-point 50 0 0 0 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-vwalk-point 52 0 0 0 0 ell pos limit) (nth n pins) (ts-mp-state-at n pins prior)))))
  (equal (getpropc 'ts-vwalk-the-trained-tape-reaches-value-normalization-after-the-complete-attention-sum-sweep
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((from (ts-pt-end pos)) (span (ts-vwalk-span pos)) (end (+ from span)))
  (implies (and (ts-pt-origin pos limit pins prior tape)
                (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
                (ts-nc-live-window-p end pins prior))
   (ts-resreg-state-p (ts-vwalk-point 52 0 0 0 0 0 pos limit) (nth end pins) (ts-mp-state-at end pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-value-sweep-events-match)
