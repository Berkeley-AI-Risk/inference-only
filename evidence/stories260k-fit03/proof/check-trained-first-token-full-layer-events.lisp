(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vtx-the-first-token-arrives-at-the-output-projection-with-its-reference-residual
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((out (ts-mp-state-at (ts-vnt-end 0) pins prior))
        (layer (ts-qjoin-embedded 0 ram tape))
        (before (ts-fj-layer-state 24 0 0 layer tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p (ts-vnt-end 0) pins prior))
    (ts-ref-x-ram-agrees-p out before tape))))
  (equal (getpropc 'ts-vtx-the-first-token-completes-the-entire-first-trained-layer-from-its-original-tape
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-vtr-first-layer-end))
        (out (ts-mp-state-at end pins prior))
        (after (acl2::tp-run-plan (acl2::tp-layer 0 0) (ts-qjoin-embedded 0 ram tape)
                   (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p end pins prior))
   (and (ts-ref-x-ram-agrees-p out after tape)
        (ts-pv-output-agrees-p out after tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 0 0 limit) (nth end pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-first-token-full-layer-events-match)
