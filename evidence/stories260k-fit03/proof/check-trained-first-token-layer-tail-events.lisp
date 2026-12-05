(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vtr-the-first-trained-layer-completes-from-the-tape-and-its-reference-residual-at-attention-exit
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-vnt-end 0)) (end (ts-vtr-first-layer-end))
        (st (ts-mp-state-at start pins prior)) (out (ts-mp-state-at end pins prior))
        (layer (ts-qjoin-embedded 0 ram tape))
        (before (ts-fj-layer-state 24 0 0 layer tape))
        (after (acl2::tp-run-plan (acl2::tp-layer 0 0) layer (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p end pins prior)
           (ts-ref-x-ram-agrees-p st before tape))
   (and (ts-ref-x-ram-agrees-p out after tape) (ts-pv-output-agrees-p out after tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 0 0 limit) (nth end pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-first-token-layer-tail-events-match)
