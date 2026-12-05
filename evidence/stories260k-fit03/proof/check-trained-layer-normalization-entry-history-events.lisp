(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-midrms-every-step-of-the-656-clock-normalizer-follows-the-reference-controller
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 10 i) (< i 656) (ts-midrms-domain pc ell pos limit))
   (ts-midrms-step pc i ell pos limit)))
  (equal (getpropc 'ts-midrms-a-live-clock-advances-the-square-sum-and-root-with-both-engines-and-lookup
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 10 i) (< i 656) (ts-midrms-domain pc ell pos limit)
      (ts-midrms-aligned-p pc i ell pos limit p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-factor-clock-p (ts-midrms-pc pc i) (ts-midrms-age i) (ts-qn-env p prior))
     (ts-midrms-aligned-p pc (1+ i) ell pos limit q (ts-row-state-after prior p)))))
  (equal (getpropc 'ts-midrms-one-normalization-entry-controls-all-656-square-sum-and-root-edges
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 656) (ts-midrms-domain pc ell pos limit)
     (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-midrms-aligned-p pc n ell pos limit (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-midrms-the-square-sum-and-root-deliver-the-first-gain-entry-with-its-actual-engines-flags-and-lookup
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-mp-state-at 656 pins prior)) (rest (nthcdr 656 pins)))
  (implies (and (ts-midrms-domain pc ell pos limit) (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
                (ts-nc-live-window-p 656 pins prior))
    (and (ts-midslot-entry-p (+ 4 pc) 0 ell pos limit rest after) (ts-fp-safe-p after) (ts-dual-lut-ready-p after)))))
  (equal (getpropc 'ts-midrms-the-scan-root-and-gain-sweep-reach-the-matrix-on-10384-consecutive-live-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((at-root (ts-mp-state-at 656 pins prior)) (gain-pins (nthcdr 656 pins)) (base (+ 4 pc))
        (after (ts-mp-state-at 10384 pins prior)))
  (implies (and (ts-midrms-domain pc ell pos limit) (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
       (ts-nc-live-window-p 10384 pins prior) (ts-midkeep-inputs-p ram tape at-root)
       (posp (ts-ret-den-value at-root)) (unsigned-byte-p 48 (ts-ff-frame-sum at-root)))
    (and (ts-midkeep-clock-history-p 64 0 (ts-midall-records 64 gain-pins) base ell at-root)
       (ts-matrix-aligned-p (+ base 4) 0 0 0 ell pos limit (ts-mp-env-at 10384 pins prior))
       (ts-ff-frame-aux-p after) (ts-dual-lut-ready-p after)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-normalization-entry-history-events-match)
