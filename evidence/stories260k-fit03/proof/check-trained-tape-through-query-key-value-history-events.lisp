(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-qjoin-the-three-complete-projections-on-one-clock-history-agree-with-the-original-layer-at-rotary-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((out (ts-mp-state-at 83968 pins prior)) (model (ts-fj-layer-state 13 ell pos ram tape)))
 (implies (and (ts-qjoin-entry-p ell pos limit pins prior)
       (ts-head-logit-frame-realizes-reference-normalization-p prior (ts-fj-layer-state 4 ell pos ram tape) tape)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (and (equal (ts-fr-word bank probe out)
          (if (< probe (ts-qjoin-rows bank)) (loghead 40 (acl2::tp-read (list bank probe) model (acl2::stories260k-fixed-rom) tape))
              (ts-fr-word bank probe prior)))
         (ts-head-logit-frame-realizes-reference-normalization-p out model tape)
         (implies (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 4 ell pos ram tape) tape) (ts-ref-x-ram-agrees-p out model tape))
         (ts-resreg-state-p (list 1 0 22 0 0 0 0 ell pos limit) (nth 83968 pins) out)))))
  (equal (getpropc 'ts-qjoin-the-94872-clocks-from-tape-intake-to-rotary-entry-establish-all-three-trained-projections
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((out (ts-mp-state-at 94872 pins prior)) (model (ts-fj-layer-state 13 0 pos (ts-qjoin-embedded pos ram tape) tape)))
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
        (ts-tailroot-state-p (ts-ed-coordinate 0 pos limit) (nth 0 pins) prior) (ts-dual-lut-ready-p prior)
        (ts-nc-live-window-p 94872 pins prior) (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape))
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (< probe (ts-qjoin-rows bank)))
    (and (equal (ts-fr-word bank probe out) (loghead 40 (acl2::tp-read (list bank probe) model (acl2::stories260k-fixed-rom) tape)))
         (ts-head-logit-frame-realizes-reference-normalization-p out model tape) (ts-ref-x-ram-agrees-p out model tape)
         (ts-resreg-state-p (list 1 0 22 0 0 0 0 0 pos limit) (nth 94872 pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-tape-through-query-key-value-history-events-match)
