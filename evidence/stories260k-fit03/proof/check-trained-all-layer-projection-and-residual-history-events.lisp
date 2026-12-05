(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-layerend-every-projection-and-residual-clock-follows-the-trained-layer-for-any-position
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-layerend-coordinate i ell pos limit)))
  (implies (and (natp i) (< i 98304) (ts-midrms-domain 59 ell pos limit))
   (and (ts-outwalk-clock-p s) (equal (ts-body-next-coordinate s) (ts-layerend-coordinate (1+ i) ell pos limit))))))
  (equal (getpropc 'ts-layerend-one-entry-determines-both-engines-through-the-complete-projection-and-residual
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 98304) (ts-midrms-domain 59 ell pos limit)
     (ts-tailroot-state-p (ts-layerend-coordinate 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-tailroot-state-p (ts-layerend-coordinate n ell pos limit) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-layerend-the-trained-gate-entry-delivers-the-engines-at-the-next-layer-or-position
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-mp-state-at 98304 pins prior)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 98304 pins prior)
      (ts-mc-aligned-p 84 0 0 0 ell pos limit (ts-qn-env (nth 0 pins) prior)) (ts-fp-safe-p prior))
    (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 ell pos limit) (nth 98304 pins) after))))
  (equal (getpropc 'ts-layerend-the-98304-clocks-after-activation-produce-the-complete-trained-layer-for-every-layer-and-position
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-mp-state-at 98304 pins prior)) (out (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 98304 pins prior)
       (ts-tailgate-output-p ell pos limit (nth 0 pins) prior ram tape))
   (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 ell pos limit) (nth 98304 pins) after)))))
  (equal (getpropc 'ts-layerend-the-410384-clock-tail-of-each-trained-layer-reaches-the-next-layer-position-or-final-normalization
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-fj-layer-state 24 ell pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape))
        (after (ts-mp-state-at 410384 pins prior)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 410384 pins prior)
    (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape)
    (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior))
   (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 ell pos limit) (nth 410384 pins) after)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-all-layer-projection-and-residual-history-events-match)
