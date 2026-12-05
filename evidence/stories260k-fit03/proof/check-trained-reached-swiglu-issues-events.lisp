(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-issue-the-225664-gate-and-up-clocks-supply-the-original-swiglu-frame
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((logical (ts-fj-layer-state 32 ell pos ram tape))
        (out (ts-mp-state-at 225664 pins prior))
        (tail (nthcdr 225664 pins)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 225664 pins prior)
        (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
        (ts-ff-frame-aux-p prior) (ts-dual-lut-ready-p prior)
        (ts-head-logit-frame-realizes-reference-normalization-p prior logical tape)
        (ts-ref-x-ram-agrees-p prior logical tape))
   (and (ts-fi-entry-p 0 ell pos limit tail out)
        (ts-fz-inputs-p 172 0 (ts-fj-layer-state 38 ell pos ram tape) tape out)))))
  (equal (getpropc 'ts-issue-the-236048-feedforward-clocks-supply-the-original-swiglu-frame
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((out (ts-mp-state-at 236048 pins prior)) (tail (nthcdr 236048 pins)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 236048 pins prior)
        (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 pins) prior)
        (unsigned-byte-p 48 (ts-ff-frame-sum prior))
        (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 28 ell pos ram tape) tape))
   (and (ts-fi-entry-p 0 ell pos limit tail out)
        (ts-fz-inputs-p 172 0 (ts-fj-layer-state 38 ell pos ram tape) tape out)))))
  (equal (getpropc 'ts-issue-the-swiglu-issue-operands-come-from-the-reached-layer
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (+ (ts-lfront-output-clock pos) 279056))
        (offset (+ (* 192 row) slot))
        (env (ts-mp-env-at (+ start offset) pins prior)))
  (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                (natp row) (< row 172) (member-equal slot '(9 58))
                (ts-nc-live-window-p (+ start (1+ offset)) pins prior))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-reached-swiglu-issues-events-match)
