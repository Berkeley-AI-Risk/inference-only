(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rw-a-fitted-sixteen-lane-write-replaces-only-the-addressed-activation-word
                   'acl2::untranslated-theorem nil (w state))
         '(let ((new (4vec-part-select (* 16 probe) 16
                (svex-eval (ts-head-activation-install-lanes 16 base (ts-head-activation-write-data) old) env)))
       (desired (if (equal column probe) (svex-eval (ts-head-score-word-form "head_score" 16) env)
                                  (4vec-part-select (* 16 probe) 16 (svex-eval old env)))))
 (implies (and (unsigned-byte-p 6 column) (unsigned-byte-p 6 probe)
               (equal (svex-eval base env) (* 16 column))
               (implies (equal column probe) (unsigned-byte-p 16 (svex-eval (ts-head-score-word-form "head_score" 16) env))))
      (equal new desired))))
  (equal (getpropc 'ts-rw-all-three-input-writers-have-the-right-strobe-and-address
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-rw-clock-p pc age row env)
  (and (equal (svex-eval (ts-sscan-enable) env) (if (equal age 7) 1 0))
       (implies (equal age 7) (equal (svex-eval (ts-res-write-base) env) (* 16 row))))))
  (equal (getpropc 'ts-rw-the-embedding-and-both-residual-stores-update-exactly-one-x-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (data (svex-eval (ts-head-score-word-form "head_score" 16) env))
        (store (and (equal age 7) (equal row probe))))
  (implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe) (ts-rw-clock-p pc age row env)
                (implies store (unsigned-byte-p 16 data)))
      (equal (ts-x-word probe (ts-row-state-after prior p)) (if store data (ts-x-word probe prior))))))
  (equal (getpropc 'ts-rw-the-two-residual-instructions-implement-their-scalar-transfer
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rw-scalar-ready pc age env) (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
    (equal (svex-eval (ts-norm-output age t) env) (svex-eval (ts-norm-output age nil) env))))
  (equal (getpropc 'ts-rw-fitted-clock-transports-the-residual-word
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
   (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-rw-scalar-ready pc age before) (unsigned-byte-p 64 word)
                 (equal (ts-norm-current age before) (ts-norm-expected age word)))
            (if (equal age 7)
                (equal (svex-eval (ts-head-score-word-form "head_score" 16) before) (ts-norm-reference-word word))
              (equal (ts-norm-current (1+ age) after) (ts-norm-expected (1+ age) word))))))
  (equal (getpropc 'ts-rw-both-residual-stores-write-the-saturated-original-scalar-and-preserve-the-other-63-cells
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior))))
  (implies (and (ts-rw-window-p 8 pc row pins prior) (unsigned-byte-p 6 probe) (unsigned-byte-p 64 word))
     (equal (ts-x-word probe (ts-mp-state-at 8 pins prior))
            (if (equal row probe) (ts-norm-reference-word word) (ts-x-word probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-residual-store-events-match)
