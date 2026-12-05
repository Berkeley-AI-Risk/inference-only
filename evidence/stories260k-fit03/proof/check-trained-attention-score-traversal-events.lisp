(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-awalk-every-live-clock-follows-the-head-position-and-component-loops
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-awalk-at n start)) (span (ts-awalk-left start)))
  (implies (and (ts-awalk-running-p start ell pos limit) (natp n) (<= n span)
                (ts-resreg-state-p start (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
    (and (ts-resreg-state-p s (nth n pins) (ts-mp-state-at n pins prior))
         (equal (ts-awalk-left s) (- span n))
         (if (equal n span) (equal s (ts-awalk-point 44 0 0 0 0 ell pos limit)) (ts-awalk-running-p s ell pos limit))))))
  (equal (getpropc 'ts-awalk-the-score-loop-runs-for-128-plus-576-clocks-per-tape-position
                   'acl2::untranslated-theorem nil (w state))
         '(let ((n (ts-awalk-span pos)))
  (implies (and (ts-rwalk-domain ell pos limit) (ts-resreg-state-p (ts-awalk-point 40 0 0 0 0 ell pos limit) (nth 0 pins) prior)
                (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-awalk-point 44 0 0 0 0 ell pos limit) (nth n pins) (ts-mp-state-at n pins prior)))))
  (equal (getpropc 'ts-awalk-the-original-tape-reaches-score-scaling-at-its-exact-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((n (ts-awalk-span pos)) (end (+ 109976 n)))
  (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p end pins prior))
   (ts-resreg-state-p (ts-awalk-point 44 0 0 0 0 0 pos limit) (nth end pins) (ts-mp-state-at end pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-score-traversal-events-match)
