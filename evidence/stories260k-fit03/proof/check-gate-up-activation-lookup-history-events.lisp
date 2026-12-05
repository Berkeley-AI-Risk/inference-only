(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-dual-lut-each-live-projection-clock-preserves-the-idle-exponential-pipeline
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p p) (ts-dual-lut-idle (ts-qn-env p prior))
      (member-equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) *ts-ff-frame-pcs*)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
     (ts-dual-lut-idle (ts-factor-rising-env p q prior))))
  (equal (getpropc 'ts-dual-lut-its-idle-condition-reads-only-registered-state
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-dual-lut-idle (ts-qn-env p prior)) (ts-dual-lut-ready-p prior)))
  (equal (getpropc 'ts-dual-lut-a-projection-clock-retains-the-registered-exponential-conditions
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p p) (ts-dual-lut-ready-p prior)
      (member-equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) *ts-ff-frame-pcs*)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
     (ts-dual-lut-ready-p (ts-row-state-after prior p))))
  (equal (getpropc 'ts-dual-both-projections-preserve-the-registered-lookup-pipeline-through-all-clears-multiplies-and-rounded-writes
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ff-both-passes-p ell w1 w3 prior) (ts-dual-lut-ready-p prior))
    (ts-dual-lut-ready-p (ts-ff-after-both w1 w3 prior))))
  (equal (getpropc 'ts-dual-the-225664-clock-projections-establish-the-activation-lookup-invariant-from-the-first-clear
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-matrix-site-p 68 0 0 ell pos limit) (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
     (ts-ff-frame-aux-p prior) (ts-dual-lut-ready-p prior) (ts-nc-live-window-p 225664 pins prior))
   (ts-exp-matches-p (ts-mp-env-at 225664 pins prior))))
  (equal (getpropc 'ts-dual-from-the-first-gate-clear-through-activation-and-sampling-the-machine-commits-the-trained-token
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (input (ts-fj-layer-state 32 4 pos ram tape))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-matrix-aligned-p 67 0 0 0 4 pos pos (ts-mp-env-at 0 pins prior))
     (ts-ff-frame-aux-p prior)
     (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape)
     (ts-dual-lut-ready-p prior) (ts-nc-live-window-p 258688 pins prior)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-gate-up-activation-lookup-history-events-match)
