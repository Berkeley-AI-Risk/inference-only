(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vnc-the-normalization-state-establishes-the-physical-fetch-and-store-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vnc-domain age row ell pos limit)
               (equal (ts-body-state env) (ts-vnc-coordinate age row ell pos limit))
               (equal (svex-eval (ts-control-cancel-form) env) 0))
  (and (ts-factor-clock-p 52 age env) (ts-qa-clock-p env)
       (implies (bitp age)
        (and (ts-ard-clock-p :normalize 52 age row 0 0 env) (ts-hraw-clock-p 52 age row env)))
       (implies (equal age 127) (ts-aw-addr-p 52 row 0 0 env)))))
  (equal (getpropc 'ts-vnc-one-live-normalization-clock-advances-the-controller-and-preserves-the-engine-invariants
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-row-state-after prior p))
        (s (ts-vnc-coordinate age row ell pos limit))
        (den (svex-eval (ts-vnd-denominator) env)))
  (implies (and (ts-vnc-domain age row ell pos limit) (ts-resreg-state-p s p prior) (ts-qn-bits-p p)
         (equal (svex-eval (ts-control-cancel-form) env) 0)
         (implies (equal age 2) (and (unsigned-byte-p 40 den) (< 0 den))))
    (ts-resreg-state-p (ts-vnc-successor age row ell pos limit) q next))))
  (equal (getpropc 'ts-vnc-a-live-attention-row-and-its-original-head-sum-determine-all-divider-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
       (natp n) (<= n 128) (ts-nc-live-window-p n pins prior))
  (ts-vnc-prefix-p n row ell pos limit pins prior)))
  (equal (getpropc 'ts-vnc-each-of-the-128-row-clocks-supplies-its-memory-and-divider-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
       (ts-nc-live-window-p 128 pins prior) (natp i) (< i 128))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p 52 i env) (ts-qa-clock-p env)
     (ts-vnc-divider-phase-p i env)
     (implies (bitp i)
       (and (ts-hraw-clock-p 52 i row env) (ts-ard-clock-p :normalize 52 i row 0 0 env)))
     (implies (equal i 127) (ts-aw-addr-p 52 row 0 0 env))
     (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at i pins prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-normalization-controller-events-match)
