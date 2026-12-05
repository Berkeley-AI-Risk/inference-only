(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fj-the-swiglu-execution-establishes-the-entire-input-vector-of-the-trained-output-projection
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fz-rows-p 172 0 records prior) (ts-fz-inputs-p 172 0 (ts-fj-layer-state 38 ell pos ram tape) tape prior))
   (ts-src-input-vector-agrees-p 86 (ts-fz-finish 172 records prior) (ts-fj-layer-state 39 ell pos ram tape) tape)))
  (equal (getpropc 'ts-fj-the-entire-swiglu-loop-preserves-every-original-residual-input
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fz-rows-p n row records prior) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-fz-finish n records prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-fj-the-original-residual-and-completed-gates-supply-both-inputs-to-the-last-projection
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-fj-layer-state 38 ell pos ram tape)) (out (ts-fj-layer-state 39 ell pos ram tape))
       (after (ts-fz-finish 172 gates prior)))
   (implies (and (ts-fz-rows-p 172 0 gates prior) (ts-fz-inputs-p 172 0 before tape prior) (ts-ref-x-ram-agrees-p prior before tape))
      (and (ts-src-input-vector-agrees-p 86 after out tape) (ts-ref-x-ram-agrees-p after out tape)))))
  (equal (getpropc 'ts-fj-the-fifth-layer-swiglu-through-sampling-commits-the-trained-token
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (entry (ts-fj-layer-state 38 4 pos ram tape))
        (before (ts-fj-layer-state 39 4 pos ram tape)) (activated (ts-fz-finish 172 gates prior))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-fz-rows-p 172 0 gates prior) (ts-fz-inputs-p 172 0 entry tape prior)
     (ts-ref-x-ram-agrees-p prior entry tape) (ts-fp-safe-p activated)
     (ts-mc-aligned-p 84 0 0 0 4 pos pos
        (ts-qn-env (ts-ms-pin zeros (ts-ms-row-pin rows (ts-sc-pin scales (ts-pc-next-pin records (nth 0 clear))))) activated))
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-swiglu-to-sampled-token-events-match)
