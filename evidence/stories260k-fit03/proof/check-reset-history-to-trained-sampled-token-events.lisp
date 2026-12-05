(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-history-clear-and-multiply-windows-replay-exactly-the-consumed-inputs
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-row-replay (ts-history-windows n chunks) prior) (ts-sscan-finish n chunks prior)))
  (equal (getpropc 'ts-history-matrix-rows-replay-on-the-original-inputs-independent-of-the-numerical-operands
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-row-replay (ts-history-dot-rows n (ts-pr-columns pc) rows) prior)
        (ts-wv-after n row pc ell ram tape rows prior)))
  (equal (getpropc 'ts-history-the-scaling-rows-replay-the-selected-input-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-row-replay (ts-history-row-inputs :scale n records) prior) (ts-pr-after n records prior)))
  (equal (getpropc 'ts-history-the-residual-rows-replay-the-selected-input-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-row-replay (ts-history-row-inputs :residual n records) prior) (ts-pv-after n records prior)))
  (equal (getpropc 'ts-history-the-gain-rows-replay-the-selected-input-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-row-replay (ts-history-row-inputs :gain n records) prior) (ts-ret-after n records prior)))
  (equal (getpropc 'ts-history-replaying-the-full-suffix-from-the-gate-clear-reaches-the-real-vocabulary-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((activated (ts-mp-state-at 258688 pins prior)) (cleared (ts-sscan-finish 64 zeros activated))
        (products (ts-wv-after 64 0 86 4 before tape rows cleared)) (scaled (ts-pr-after 64 scales products))
        (after (ts-pv-after 64 records scaled)) (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after))))
    (equal (ts-row-replay (ts-history-gate-to-head pins zeros rows scales records clear chunks scale root-pins gains) prior) frame)))
  (equal (getpropc 'ts-history-the-serial-protocol-recovers-the-draw-words-from-the-entire-reset-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-row-state-after powerup (list 0 first-rx))) (frame (ts-row-replay before-frame start))
        (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))
   (implies (and (bitp first-rx) (ts-link-core-history-p pins start) (<= 262144 (len head-pins)) (<= 2048 (len mass-pins)))
     (and (equal words (ts-history-words-from-reset pins start)) (ts-rng-words-p words)))))
  (equal (getpropc 'ts-history-from-reset-the-protocol-draw-and-trained-logits-determine-the-fitted-tape-write
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay before-gate start))
        (rom (acl2::stories260k-fixed-rom)) (input (ts-fj-layer-state 32 4 pos ram tape))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (before-frame (append before-gate (ts-history-gate-to-head pins zeros rows scales records clear chunks scale root-pins gains)))
        (history (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
        (words (ts-history-words-from-reset history start))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (bitp first-rx) (ts-link-core-history-p history start) (unsigned-byte-p 7 pos) (ts-matrix-aligned-p 67 0 0 0 4 pos pos (ts-mp-env-at 0 pins prior))
     (ts-ff-frame-aux-p prior)
     (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape)
     (ts-dual-lut-ready-p prior) (ts-nc-live-window-p 258688 pins prior)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-history-sampler-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (ts-tx-observed-wire history start) (car (ts-link-from-reset (ts-link-core-rows history start))))
        (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-reset-history-to-trained-sampled-token-events-match)
