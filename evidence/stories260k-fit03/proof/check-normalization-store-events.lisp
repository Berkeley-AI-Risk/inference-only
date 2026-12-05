(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-norm-every-age-implements-its-data-transfer
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-norm-age-p age) (ts-norm-live-p age env)
               (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
    (equal (svex-eval (ts-norm-output age t) env) (svex-eval (ts-norm-output age nil) env))))
  (equal (getpropc 'ts-norm-clamped-word-is-the-reference-result
                   'acl2::untranslated-theorem nil (w state))
         '(implies (unsigned-byte-p 64 (svex-eval form env))
     (equal (svex-eval (ts-norm-clamped form) env) (ts-norm-reference-word (svex-eval form env)))))
  (equal (getpropc 'ts-norm-final-store-bus-from-the-issued-quotient
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (svex-eval (ts-norm-a "a_q" nil) (ts-row-edge-env (caar pins) (cadar pins) prior))))
  (implies (and (ts-norm-clocks-p 0 pins prior) (unsigned-byte-p 64 word))
     (equal (svex-eval (ts-head-score-word-form "head_score" 16) (ts-norm-final-env pins prior))
            (ts-norm-reference-word word)))))
  (equal (getpropc 'ts-norm-physical-store-installs-the-complete-sixteen-bit-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (old (ts-head-activation-column-word probe prior))
        (data (svex-eval (ts-head-score-word-form "head_score" 16) env))
        (store (and (equal (svex-eval (ts-head-clock-field :age) env) 7)
                    (equal probe (svex-eval (ts-head-clock-field :row) env))))
        (new (ts-head-activation-column-word probe (ts-row-state-after prior (list rst rx)))))
   (implies (and (bitp rst) (bitp rx) (ts-head-activation-phase-p 97 env) (unsigned-byte-p 6 probe)
                 (implies store (unsigned-byte-p 16 data)))
            (equal new (if store data old)))))
  (equal (getpropc 'ts-norm-the-reached-cursor-supplies-all-eight-clocks-and-the-write-address
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-norm-age-p age) (equal (+ age (len pins)) 8)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
               (equal (ts-body-current pins prior) (ts-norm-cursor age row pos))
               (ts-clearing-clock-pins-p pins prior))
          (and (ts-norm-clocks-p age pins prior) (ts-norm-row-history-p row pins prior))))
  (equal (getpropc 'ts-norm-eight-uncancelled-clocks-store-the-reference-saturation
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (svex-eval (ts-norm-a "a_q" nil) (ts-row-edge-env (caar pins) (cadar pins) prior))))
  (implies (and (equal (len pins) 8) (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (unsigned-byte-p 7 pos)
                (equal (ts-body-current pins prior) (ts-norm-cursor 0 row pos))
                (ts-clearing-clock-pins-p pins prior) (unsigned-byte-p 64 word))
     (equal (ts-head-activation-column-word probe (ts-row-replay pins prior))
            (if (equal probe row) (ts-norm-reference-word word) (ts-head-activation-column-word probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-normalization-store-events-match)
