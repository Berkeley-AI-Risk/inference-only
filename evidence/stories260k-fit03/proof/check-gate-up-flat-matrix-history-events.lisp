(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-mat-a-row-of-multiply-windows-replays-the-original-pin-history
                   'acl2::untranslated-theorem nil (w state))
         '(implies (natp n)
   (equal (ts-sscan-finish n (ts-mat-windows n pins) prior) (ts-mp-state-at (* 8 n) pins prior))))
  (equal (getpropc 'ts-mat-one-reached-gate-or-up-column-determines-all-remaining-read-and-multiply-windows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc row 0 ell pos limit) (natp col) (natp n) (<= (+ col n) 64)
    (ts-nc-live-window-p (* 8 n) pins prior) (ts-mat-column-entry pc row col ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-fq-run-p n pc ell row col (ts-mat-windows n pins) prior)
        (ts-mat-column-entry pc row (+ col n) ell pos limit (ts-mp-env-at (* 8 n) pins prior)))))
  (equal (getpropc 'ts-mat-one-entry-determines-the-multiply-schedule-and-terminal-state-of-all-remaining-rows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit) (natp row) (natp n) (<= (+ row n) 172)
    (ts-nc-live-window-p (* 512 n) pins prior) (ts-mat-row-entry pc row 63 ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-fm-rows-p n row pc ell (ts-mat-rows n pins) prior)
        (equal (ts-fm-after n (ts-mat-rows n pins) prior) (ts-mp-state-at (* 512 n) pins prior))
        (ts-mat-row-entry pc (+ row n) 63 ell pos limit (ts-mp-env-at (* 512 n) pins prior)))))
  (equal (getpropc 'ts-mat-one-clear-entry-determines-all-remaining-gate-or-up-clears
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(67 71)) (ts-matrix-site-p pc 0 0 ell pos limit) (natp n) (natp row) (<= (+ row n) 172)
    (ts-nc-live-window-p (* 8 n) pins prior) (ts-mat-row-entry pc row 0 ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-fc-clear-rows-p n pc row (ts-mat-windows n pins) prior)
        (ts-mat-row-entry pc (+ row n) 0 ell pos limit (ts-mp-env-at (* 8 n) pins prior)))))
  (equal (getpropc 'ts-mat-a-single-uncancelled-history-determines-the-clear-and-multiply-schedules-and-division-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clear-pc (ts-fm-clear-pc pc)) (clears (ts-mat-windows 172 pins)) (rows (ts-mat-rows 172 (nthcdr 1376 pins)))
        (cleared (ts-mp-state-at 1376 pins prior)) (out (ts-mp-state-at 89440 pins prior)))
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit)
              (ts-matrix-aligned-p clear-pc 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
              (ts-nc-live-window-p 89440 pins prior))
   (and (ts-fc-clear-rows-p 172 clear-pc 0 clears prior) (ts-fm-rows-p 172 0 pc ell rows cleared)
        (equal (ts-ff-products clears rows prior) out)
        (ts-matrix-aligned-p (1+ pc) 0 0 0 ell pos limit (ts-mp-env-at 89440 pins prior))))))
  (equal (getpropc 'ts-mat-the-89440-clock-clear-and-multiply-reaches-the-first-division-with-all-trained-dots
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 89440 pins prior)))
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit)
              (ts-matrix-aligned-p (ts-fm-clear-pc pc) 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
              (ts-nc-live-window-p 89440 pins prior) (unsigned-byte-p 9 probe) (< probe 172)
              (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
   (and (equal (logext 40 (ts-gw-word (equal pc 68) probe out)) (ts-fq-dot pc ell probe ram tape))
        (ts-matrix-aligned-p (1+ pc) 0 0 0 ell pos limit (ts-mp-env-at 89440 pins prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-gate-up-flat-matrix-history-events-match)
