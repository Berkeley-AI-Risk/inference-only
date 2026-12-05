(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp k) (natp n) (ts-nc-live-window-p (+ k n) pins prior))
    (ts-nc-live-window-p n (nthcdr k pins) (ts-mp-state-at k pins prior))))
  (equal (getpropc 'ts-fi-the-state-after-the-activation-records-is-the-state-after-the-corresponding-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (natp n)
   (equal (ts-fz-finish n (ts-fi-records n pins) prior) (ts-mp-state-at (* 192 n) pins prior))))
  (equal (getpropc 'ts-fi-a-single-entry-determines-the-control-and-arithmetic-history-of-every-activation-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-fi-range-p n row ell pos limit pins ram tape prior)
   (and (ts-fz-rows-p n row (ts-fi-records n pins) prior)
     (ts-fk-aligned-p 192 (+ -1 row n) ell pos limit (ts-qn-env q (ts-mp-state-at (* 192 n) pins prior))))))
  (equal (getpropc 'ts-fi-one-layer-of-33024-activation-clocks-reaches-the-output-projection
                   'acl2::untranslated-theorem nil (w state))
         '(let ((ram38 (ts-fj-layer-state 38 ell pos ram tape)) (ram39 (ts-fj-layer-state 39 ell pos ram tape))
       (after (ts-mp-state-at 33024 pins prior)))
 (implies (and (ts-fi-entry-p 0 ell pos limit pins prior) (ts-nc-live-window-p 33024 pins prior)
     (ts-fz-inputs-p 172 0 ram38 tape prior) (ts-ref-x-ram-agrees-p prior ram38 tape))
    (and (ts-src-input-vector-agrees-p 86 after ram39 tape) (ts-ref-x-ram-agrees-p after ram39 tape)
         (ts-mc-aligned-p 84 0 0 0 ell pos limit (ts-qn-env q after)) (ts-fp-safe-p after)))))
  (equal (getpropc 'ts-fi-the-fifth-layer-activation-on-one-trace-through-sampling-commits-the-trained-token
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (entry (ts-fj-layer-state 38 4 pos ram tape))
        (before (ts-fj-layer-state 39 4 pos ram tape)) (activated (ts-mp-state-at 33024 pins prior))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-fi-entry-p 0 4 pos pos pins prior) (ts-nc-live-window-p 33024 pins prior) (ts-fz-inputs-p 172 0 entry tape prior)
     (ts-ref-x-ram-agrees-p prior entry tape)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-swiglu-layer-execution-events-match)
