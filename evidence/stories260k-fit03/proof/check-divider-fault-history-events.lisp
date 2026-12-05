(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-div-reset-or-cancel-clears-both-divide-by-zero-flags
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (equal (svex-eval (ts-control-cancel-form) before) 1)) (ts-div-safe-flags-p after))))
  (equal (getpropc 'ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-slow-input-ready-p nil before) (< (svex-eval (ts-launch-observe :pc) before) 99)
                (ts-div-safe-flags-p before) (ts-div-source-ready-p before)) (ts-div-safe-flags-p after))))
  (equal (getpropc 'ts-div-the-five-variable-sources-suffice-through-every-pre-scoring-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s) (ts-run-before-head-p s pins)
               (ts-iter-engines-match-p pins prior) (ts-div-flags-at-p pins prior) (ts-div-contacts-p pins prior))
    (ts-iter-contacts-p pins prior)))
  (equal (getpropc 'ts-div-the-decoded-request-has-no-divider-fault-at-retirement
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-div-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
          (ts-iter-request-p rst rx prior receiver regs transmitter cached prefix clears scan)))
  (equal (getpropc 'ts-div-the-five-operand-sites-suffice-for-every-trained-score
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs)))) (store (ts-head-arithmetic-slot-env (+ (* 512 row) 511) scan start))
        (score (ts-head-logit-reference-row-score row pos ram tape)) (word (loghead 40 score)))
  (implies (and (ts-div-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape)
                (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
     (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
          (equal (logext 40 (svex-eval (ts-head-score-word-form "head_score" 40) store)) score)
          (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
          (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
          (equal (svex-eval (ts-sampler-write-data-form plane) store)
                 (if (equal plane 0) (4vec-part-select 0 32 word) (4vec-part-select 32 8 word)))))))
  (equal (getpropc 'ts-div-the-five-operand-sites-suffice-for-the-sampler-maximum
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs))))
        (next (ts-row-edge-env next-rst next-rx (ts-head-arithmetic-slot-state 262144 scan start))))
  (implies (and (ts-div-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape))
     (and (equal (svex-eval (ts-control-phase-form) next) 1)
          (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) next))
          (equal (logext 40 (svex-eval (ts-score-path-best-form) next))
                 (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-divider-fault-history-events-match)
