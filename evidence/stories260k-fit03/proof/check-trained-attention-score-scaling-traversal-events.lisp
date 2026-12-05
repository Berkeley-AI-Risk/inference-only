(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-scale-every-live-clock-visits-the-required-head-position-and-instruction
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-scale-at n start)) (from (ts-scale-at-time start)) (span (ts-scale-span pos)))
  (implies (and (ts-scale-running-p start ell pos limit) (natp n) (<= (+ from n) span)
       (ts-resreg-state-p start (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (and (ts-resreg-state-p s (nth n pins) (ts-mp-state-at n pins prior))
        (equal (ts-scale-at-time s) (+ from n))
        (if (equal (+ from n) span) (equal s (ts-scale-point 47 0 0 0 ell pos limit)) (ts-scale-running-p s ell pos limit))))))
  (equal (getpropc 'ts-scale-all-eight-heads-reach-the-exponential-loop-after-1152-clocks-per-causal-position
                   'acl2::untranslated-theorem nil (w state))
         '(let ((n (ts-scale-span pos)))
  (implies (and (ts-rwalk-domain ell pos limit)
                (ts-resreg-state-p (ts-scale-point 44 0 0 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-scale-point 47 0 0 0 ell pos limit) (nth n pins) (ts-mp-state-at n pins prior)))))
  (equal (getpropc 'ts-scale-the-original-trained-tape-reaches-the-exponential-loop
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((from (+ 109976 (ts-awalk-span pos))) (end (+ from (ts-scale-span pos))))
  (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p end pins prior))
    (ts-resreg-state-p (ts-scale-point 47 0 0 0 0 pos limit) (nth end pins) (ts-mp-state-at end pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-score-scaling-traversal-events-match)
