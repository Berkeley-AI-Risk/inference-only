(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lready-all-172-activation-rows-finish-with-an-idle-lookup
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fi-entry-p 0 ell pos limit pins prior) (ts-nc-live-window-p 33024 pins prior)
               (ts-fz-inputs-p 172 0 ram tape prior))
  (ts-dual-lut-ready-p (ts-mp-state-at 33024 pins prior))))
  (equal (getpropc 'ts-lready-the-last-projection-and-residual-leave-the-lookup-ready-for-the-next-layer
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-midrms-domain 59 ell pos limit)
               (ts-nc-live-window-p 98304 pins prior)
               (ts-mc-aligned-p 84 0 0 0 ell pos limit (ts-qn-env (nth 0 pins) prior))
               (ts-fp-safe-p prior) (ts-dual-lut-ready-p prior))
   (ts-dual-lut-ready-p (ts-mp-state-at 98304 pins prior))))
  (equal (getpropc 'ts-lready-the-410384-clock-layer-tail-restores-lookup-readiness
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 410384 pins prior)
                (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior)
                (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape))
    (ts-dual-lut-ready-p (ts-mp-state-at 410384 pins prior)))))
  (equal (getpropc 'ts-lready-the-complete-trained-layer-restores-lookup-readiness
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
   (ts-dual-lut-ready-p (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))))
  (equal (getpropc 'ts-lready-a-completed-layer-delivers-the-next-normalizer-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clock (ts-lfront-layer-clock pos)) (out (ts-mp-state-at clock pins prior)))
  (implies (and (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape) (< ell 4))
    (ts-midrms-aligned-p 2 0 (1+ ell) pos limit (nth clock pins) out))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-lookup-successor-events-match)
