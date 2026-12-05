(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lfront-the-layer-attention-prefix-delivers-the-executable-projection-boundary
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-lfront-output-clock pos)) (out (ts-mp-state-at end pins prior))
        (model (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
    (and (ts-ref-x-ram-agrees-p out model tape) (ts-src-input-vector-agrees-p 55 out model tape)
         (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth end pins) out)))))
  (equal (getpropc 'ts-lfront-the-complete-fitted-layer-agrees-with-the-executable-layer
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))
       (model (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
   (and (ts-ref-x-ram-agrees-p out model tape) (ts-pv-output-agrees-p out model tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 ell pos limit) (nth (ts-lfront-layer-clock pos) pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-complete-execution-events-match)
