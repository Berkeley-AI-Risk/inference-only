(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lfront-the-10384-attention-normalization-clocks-establish-the-trained-query-input-in-every-layer
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((after (ts-mp-state-at 10384 pins prior)) (model (ts-fj-layer-state 4 ell pos ram tape)))
  (implies (and (ts-midrms-domain 2 ell pos limit)
       (ts-midrms-aligned-p 2 0 ell pos limit (nth 0 pins) prior) (ts-nc-live-window-p 10384 pins prior)
       (ts-ref-x-ram-agrees-p prior ram tape))
    (and (ts-head-logit-frame-realizes-reference-normalization-p after model tape) (ts-ref-x-ram-agrees-p after model tape)
       (ts-qwalk-domain 12 ell pos limit)
       (ts-resreg-state-p (ts-qwalk-coordinate 12 0 ell pos limit) (nth 10384 pins) after)))))
  (equal (getpropc 'ts-lfront-the-94352-clocks-from-layer-entry-match-the-original-query-key-and-value-projections
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 94352 pins prior)) (model (ts-fj-layer-state 13 ell pos ram tape)))
  (implies (and (ts-lfront-entry-p ell pos limit pins prior ram tape)
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (< probe (ts-qjoin-rows bank)))
    (and (equal (ts-fr-word bank probe out) (loghead 40 (ts-rmodel-read bank probe model tape)))
         (ts-head-logit-frame-realizes-reference-normalization-p out model tape)
         (ts-ref-x-ram-agrees-p out model tape)
         (ts-resreg-state-p (list 1 0 22 0 0 0 0 ell pos limit) (nth 94352 pins) out)))))
  (equal (getpropc 'ts-lfront-the-108944-layer-clocks-deliver-the-trained-rotated-query-and-key-vectors
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lfront-to-rotation-p ell pos limit pins prior ram tape) (ts-rbind-lane-p bank probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at 108944 pins prior))
       (loghead 40 (ts-rmodel-read bank probe (ts-fj-layer-state 15 ell pos ram tape) tape)))))
  (equal (getpropc 'ts-lfront-the-108944-layer-clocks-deliver-the-trained-value-vector-and-residual-at-cache-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 108944 pins prior)) (model (ts-fj-layer-state 15 ell pos ram tape)))
 (implies (and (ts-lfront-to-rotation-p ell pos limit pins prior ram tape) (unsigned-byte-p 5 probe))
   (and (equal (ts-fr-word :v probe out) (loghead 40 (ts-rmodel-read :v probe model tape)))
        (ts-ref-x-ram-agrees-p out model tape)
        (ts-resreg-state-p (list 1 0 38 0 0 0 0 ell pos limit) (nth 108944 pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-front-through-rotation-events-match)
