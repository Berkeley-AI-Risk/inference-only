(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-head-logit-model-frame-produces-the-original-reference-score
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 9 row)
                       (ts-head-logit-frame-realizes-reference-normalization-p
                        frame (ts-head-logit-reference-normalization pos ram tape) tape))
                  (and (equal (ts-head-logit-model-row-dot 64 row 0 frame)
                              (ts-head-logit-reference-row-score row pos ram tape))
                       (signed-byte-p 40 (ts-head-logit-reference-row-score row pos ram tape)))))
  (equal (getpropc 'ts-head-logit-cleared-head-scan-writes-each-reference-score
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (first (ts-head-arithmetic-slot-env 0 pins prior))
                (store (ts-head-arithmetic-slot-env (+ (* 512 row) 511) pins prior))
                (score (ts-head-logit-reference-row-score row pos ram tape))
                (word (loghead 40 score)))
           (implies (and (equal (len clears) 4096)
                         (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
                         (ts-head-entry-live-clear-window-p clears frame 0)
                         (ts-head-logit-frame-realizes-reference-normalization-p
                          frame (ts-head-logit-reference-normalization pos ram tape) tape)
                         (equal (svex-eval (ts-control-cancel-form) first) 0)
                         (<= 262144 (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
                         (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
                    (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
                         (equal (svex-eval (ts-head-score-word-form "head_score" 40) store) word)
                         (equal (logext 40 (svex-eval (ts-head-score-word-form "head_score" 40) store)) score)
                         (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
                         (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
                         (equal (svex-eval (ts-sampler-write-data-form plane) store)
                                (if (equal plane 0) (4vec-part-select 0 32 word)
                                  (4vec-part-select 32 8 word)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-head-reference-scores-events-match)
