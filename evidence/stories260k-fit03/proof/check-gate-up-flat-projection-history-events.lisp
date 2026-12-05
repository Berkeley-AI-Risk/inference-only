(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-scale-the-136-clock-divider-record-ends-at-its-original-history-state
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-pr-run-record (ts-scale-record pins) prior) (ts-mp-state-at 136 pins prior)))
  (equal (getpropc 'ts-scale-the-136-clock-history-supplies-the-whole-gate-or-up-scaling-record-and-successor
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clip (1+ pc)) (out (ts-mp-state-at 136 pins prior)) (record (ts-scale-record pins)))
 (implies (and (member-equal pc '(69 73)) (ts-matrix-div-domain pc row ell pos limit) (ts-nc-live-window-p 136 pins prior)
       (ts-ds-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior)) (ts-ff-frame-aux-p prior))
   (and (ts-ff-scale-record-p pc row record prior) (ts-ff-frame-aux-p out)
        (ts-matrix-aligned-p clip 8 row 0 ell pos limit (ts-qn-env q out))))))
  (equal (getpropc 'ts-scale-one-division-entry-determines-all-remaining-rounded-writes-and-the-final-controller-state
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit) (natp row) (natp n) (<= (+ row n) 172)
   (ts-nc-live-window-p (* 136 n) pins prior) (ts-scale-row-entry pc row ell pos limit (ts-mp-env-at 0 pins prior)) (ts-ff-frame-aux-p prior))
  (let ((out (ts-mp-state-at (* 136 n) pins prior)))
   (and (ts-ff-scaling-p n row pc (ts-scale-records n pins) prior)
        (equal (ts-pr-after n (ts-scale-records n pins) prior) out) (ts-ff-frame-aux-p out)
        (ts-scale-row-entry pc (+ row n) ell pos limit (ts-mp-env-at (* 136 n) pins prior))))))
  (equal (getpropc 'ts-scale-the-112832-clock-history-executes-a-whole-trained-projection-and-enters-its-successor
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pass (ts-scale-pass pins)) (out (ts-mp-state-at 112832 pins prior)))
  (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit)
    (ts-matrix-aligned-p (ts-fm-clear-pc pc) 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
    (ts-ff-frame-aux-p prior) (ts-nc-live-window-p 112832 pins prior))
   (and (ts-ff-pass-p pc ell pass prior) (equal (ts-ff-pass-after pass prior) out)
        (ts-ff-frame-aux-p out) (ts-matrix-aligned-p (+ 3 pc) 0 0 0 ell pos limit (ts-mp-env-at 112832 pins prior))))))
  (equal (getpropc 'ts-scale-one-clear-entry-and-225664-clocks-execute-both-gate-and-up-projections-before-activation
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((w1 (ts-scale-pass pins)) (w3 (ts-scale-pass (nthcdr 112832 pins))) (out (ts-mp-state-at 225664 pins prior)))
  (implies (and (ts-matrix-site-p 68 0 0 ell pos limit) (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
      (ts-ff-frame-aux-p prior) (ts-nc-live-window-p 225664 pins prior))
   (and (ts-ff-both-passes-p ell w1 w3 prior) (equal (ts-ff-after-both w1 w3 prior) out)
        (ts-ff-frame-aux-p out) (ts-matrix-aligned-p 75 0 0 0 ell pos limit (ts-mp-env-at 225664 pins prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-gate-up-flat-projection-history-events-match)
