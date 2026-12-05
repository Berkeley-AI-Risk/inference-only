(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-iter-engine-clock-and-model-cursor-preserve-the-age-invariant
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp root) (ts-body-canonical-active-p s) (< (nth 2 s) 99) (ts-iter-consistent-p root s words))
   (ts-iter-consistent-p root (ts-body-next-coordinate s) (ts-iter-next root s words))))
  (equal (getpropc 'ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-engine-active-p env) (ts-iter-agrees-p t env) (ts-iter-agrees-p nil env) (ts-iter-extra-contacts-p env))
     (ts-engine-ready-p env)))
  (equal (getpropc 'ts-iter-fitted-engines-supply-every-handshake-through-the-program-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s) (ts-run-before-head-p s pins)
               (ts-iter-engines-match-p pins prior) (ts-iter-contacts-p pins prior))
    (ts-run-contacts-p pins prior)))
  (equal (getpropc 'ts-iter-the-decoded-request-satisfies-all-fitted-handshakes
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-iter-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
          (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)))
  (equal (getpropc 'ts-iter-decoded-step-scores-all-tokens-with-the-derived-engine-handshakes
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs)))) (store (ts-head-arithmetic-slot-env (+ (* 512 row) 511) scan start))
        (score (ts-head-logit-reference-row-score row pos ram tape)) (word (loghead 40 score)))
  (implies (and (ts-iter-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape)
                (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
     (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
          (equal (logext 40 (svex-eval (ts-head-score-word-form "head_score" 40) store)) score)
          (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
          (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
          (equal (svex-eval (ts-sampler-write-data-form plane) store)
                 (if (equal plane 0) (4vec-part-select 0 32 word) (4vec-part-select 32 8 word)))))))
  (equal (getpropc 'ts-iter-decoded-step-starts-sampling-with-the-derived-engine-handshakes
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs))))
        (next (ts-row-edge-env next-rst next-rx (ts-head-arithmetic-slot-state 262144 scan start))))
  (implies (and (ts-iter-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape))
     (and (equal (svex-eval (ts-control-phase-form) next) 1)
          (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) next))
          (equal (logext 40 (svex-eval (ts-score-path-best-form) next))
                 (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-engine-deadlines-events-match)
