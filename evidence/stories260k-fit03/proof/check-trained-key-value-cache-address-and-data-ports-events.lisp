(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kport-the-physical-cache-enables-and-write-address-select-the-retiring-bank-layer-position-and-row
                   'acl2::untranslated-theorem nil (w state))
         '(let ((ell (svex-eval (ts-launch-observe :layer) env)) (pos (svex-eval (ts-launch-observe :position) env)) (row (svex-eval (ts-gain-row) env)))
 (implies (and (ts-kport-clock-p env) (booleanp v) (bitp b))
  (and (equal (svex-eval (ts-kcell-enable v b) env) (if (ts-kport-write-p v b env) 1 0))
       (implies (ts-kport-retire-p v env) (equal (svex-eval (ts-kcell-address v) env) (ts-kport-index ell pos row)))))))
  (equal (getpropc 'ts-kport-the-key-and-value-copy-ports-take-the-low-16-physical-result-bits
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kport-clock-p env) (ts-kport-retire-p v env) (unsigned-byte-p 40 (svex-eval (ts-kport-word) env))
               (booleanp v) (natp p) (< p 16))
    (equal (4vec-part-select 0 1 (svex-eval (ts-kcell-data v p) env)) (4vec-part-select p 1 (svex-eval (ts-kport-word) env)))))
  (equal (getpropc 'ts-kport-a-fitted-clock-writes-only-the-scheduled-cache-bit
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-kport-word) env))
        (index (ts-kport-index (svex-eval (ts-launch-observe :layer) env)
                (svex-eval (ts-launch-observe :position) env) (svex-eval (ts-gain-row) env)))
        (written (ts-kport-write-p v b env)))
  (implies (and (ts-qn-bits-p pin) (ts-kport-clock-p env) (booleanp v) (bitp b)
                (natp p) (< p 16) (unsigned-byte-p 14 probe)
                (implies written (unsigned-byte-p 40 word)))
   (equal (ts-kcell-bit v b p probe (ts-row-state-after prior pin))
          (if (and written (equal probe index)) (4vec-part-select p 1 word)
            (ts-kcell-bit v b p probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-key-value-cache-address-and-data-ports-events-match)
