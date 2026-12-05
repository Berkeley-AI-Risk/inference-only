(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-pe-matching-source-cells-establish-the-program-input-width
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (natp ell) (member-equal pc '(55 86)))
    (ts-pr-program-input-p pc ell ram tape)))
  (equal (getpropc 'ts-pe-output-projections-run-the-corresponding-three-blocks-of-the-original-layer
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (before (acl2::s14-m1-layer-state (ts-pe-start-block pc) ell pos ram rom tape)))
 (implies (member-equal pc '(55 86))
  (equal (ts-pr-program-output pc ell pos before tape) (acl2::s14-m1-layer-state (ts-pe-end-block pc) ell pos ram rom tape)))))
  (equal (getpropc 'ts-pe-last-layer-projection-establishes-the-model-inputs-to-the-final-residual
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (before (acl2::s14-m1-layer-state 39 4 pos ram rom tape))
        (model (acl2::s14-m1-layer-state 42 4 pos ram rom tape)) (cleared (ts-sscan-finish 64 zeros prior))
        (products (ts-wv-after 64 0 86 4 before tape rows cleared)) (scaled (ts-pr-after 64 scales products)))
 (implies (and (unsigned-byte-p 7 pos) (ts-src-input-vector-agrees-p 86 prior before tape)
       (ts-ref-x-ram-agrees-p prior before tape) (ts-fp-safe-p prior)
       (ts-mc-aligned-p 84 0 0 0 4 pos pos (ts-qn-env (ts-ms-pin zeros (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 84 zeros prior) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products))
   (and (ts-ref-x-ram-agrees-p scaled model tape) (ts-pv-output-agrees-p scaled model tape)
        (ts-pc-aligned-p 88 0 0 4 pos pos (ts-qn-env next scaled))))))
  (equal (getpropc 'ts-pe-the-final-trained-output-projection-through-sampling-commits-the-reference-token
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (before (acl2::s14-m1-layer-state 39 4 pos ram rom tape))
        (cleared (ts-sscan-finish 64 zeros prior)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-src-input-vector-agrees-p 86 prior before tape)
     (ts-ref-x-ram-agrees-p prior before tape) (ts-fp-safe-p prior)
     (ts-mc-aligned-p 84 0 0 0 4 pos pos
        (ts-qn-env (ts-ms-pin zeros (ts-ms-row-pin rows (ts-sc-pin scales (ts-pc-next-pin records (nth 0 clear))))) prior))
     (ts-ms-live 64 84 zeros prior) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-to-sampled-token-events-match)
