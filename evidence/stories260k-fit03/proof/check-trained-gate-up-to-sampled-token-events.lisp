(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ff-the-two-trained-projections-supply-the-complete-activation-input-and-original-residual
                   'acl2::untranslated-theorem nil (w state))
         '(let ((ram32 (ts-fj-layer-state 32 ell pos ram tape)) (ram38 (ts-fj-layer-state 38 ell pos ram tape))
       (after (ts-ff-after-both w1 w3 prior)))
 (implies (and (natp ell) (ts-ff-both-passes-p ell w1 w3 prior)
       (ts-head-logit-frame-realizes-reference-normalization-p prior ram32 tape) (ts-ref-x-ram-agrees-p prior ram32 tape))
    (and (ts-fz-inputs-p 172 0 ram38 tape after) (ts-ref-x-ram-agrees-p after ram38 tape)))))
  (equal (getpropc 'ts-ff-the-fifth-layer-gate-and-up-projections-through-sampling-commit-the-trained-token
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (input (ts-fj-layer-state 32 4 pos ram tape))
        (activation-entry (ts-ff-after-both w1 w3 prior))
        (before (ts-fj-layer-state 39 4 pos ram tape)) (activated (ts-mp-state-at 33024 pins activation-entry))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-ff-both-passes-p 4 w1 w3 prior)
     (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape)
     (ts-fi-entry-p 0 4 pos pos pins activation-entry) (ts-nc-live-window-p 33024 pins activation-entry)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-gate-up-to-sampled-token-events-match)
