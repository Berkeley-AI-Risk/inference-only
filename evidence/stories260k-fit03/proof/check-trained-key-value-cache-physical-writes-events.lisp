(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kcell-all-64-cache-planes-implement-the-addressed-one-bit-write-or-hold
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp v) (bitp b) (natp p) (< p 16))
    (equal (ts-kcell-ram v b p t) (ts-kcell-next v b p))))
  (equal (getpropc 'ts-kcell-the-next-cache-plane-is-the-one-bit-write-at-the-common-address
                   'acl2::untranslated-theorem nil (w state))
         '(let ((we (svex-eval (ts-kcell-enable v b) env)) (wa (svex-eval (ts-kcell-address v) env))
       (old (svex-eval (ts-kcell-ram v b p nil) env)) (d (svex-eval (ts-kcell-data v p) env)))
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16) (bitp we))
   (equal (svex-eval (ts-kcell-ram v b p t) env)
     (4vec-concat 16384 (if (equal we 1) (4vec-part-install wa 1 old d) old) 0)))))
  (equal (getpropc 'ts-kcell-one-fitted-clock-only-overwrites-the-addressed-bit-in-an-enabled-cache-plane
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (we (svex-eval (ts-kcell-enable v b) env)) (addr (svex-eval (ts-kcell-address v) env))
        (data (svex-eval (ts-kcell-data v p) env)))
 (implies (and (ts-qn-bits-p pin) (booleanp v) (bitp b) (natp p) (< p 16)
       (bitp we) (unsigned-byte-p 14 addr) (unsigned-byte-p 14 probe))
    (equal (ts-kcell-bit v b p probe (ts-row-state-after prior pin))
       (if (and (equal we 1) (equal probe addr)) (4vec-part-select 0 1 data) (ts-kcell-bit v b p probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-key-value-cache-physical-writes-events-match)
