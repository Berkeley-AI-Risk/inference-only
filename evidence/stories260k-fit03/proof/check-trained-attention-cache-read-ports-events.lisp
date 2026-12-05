(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-krd-all-64-fitted-cache-read-planes-select-the-addressed-bit-or-hold
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp v) (bitp b) (natp p) (< p 16)) (equal (ts-krd-q v b p t) (ts-krd-next v b p))))
  (equal (getpropc 'ts-krd-a-cache-read-captures-the-selected-four-valued-memory-bit
                   'acl2::untranslated-theorem nil (w state))
         '(let ((en (svex-eval (ts-krd-enable v b) env)) (ra (svex-eval (ts-krd-address v) env)))
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16) (bitp en) (implies (equal en 1) (unsigned-byte-p 14 ra)))
  (equal (4vec-part-select 0 1 (svex-eval (ts-krd-q v b p t) env))
     (if (equal en 1) (4vec-part-select ra 1 (svex-eval (ts-kcell-ram v b p nil) env))
       (4vec-part-select 0 1 (svex-eval (ts-krd-q v b p nil) env)))))))
  (equal (getpropc 'ts-krd-the-cache-enables-and-address-select-the-layer-referenced-position-and-head-pair
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-krd-clock-p v age head col inner ell env) (bitp b))
   (and (equal (svex-eval (ts-krd-enable v b) env) (if (and (equal age 0) (equal b (ts-krd-bank ell))) 1 0))
        (implies (equal age 0) (equal (svex-eval (ts-krd-address v) env) (ts-kport-index ell col (ts-krd-row head inner)))))))
  (equal (getpropc 'ts-krd-one-attention-clock-loads-only-the-selected-cache-plane
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p pin) (ts-krd-clock-p v age head col inner ell (ts-qn-env pin prior))
           (booleanp v) (bitp b) (natp p) (< p 16))
  (equal (ts-krd-bit v b p (ts-row-state-after prior pin))
    (if (and (equal age 0) (equal b (ts-krd-bank ell)))
     (ts-kcell-bit v b p (ts-kport-index ell col (ts-krd-row head inner)) prior) (ts-krd-bit v b p prior)))))
  (equal (getpropc 'ts-krd-the-two-read-clocks-deliver-the-original-cache-bit-at-arithmetic-issue
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p read) (ts-qn-bits-p hold) (booleanp v) (natp p) (< p 16)
       (ts-krd-clock-p v 0 head col inner ell (ts-qn-env read prior))
       (ts-krd-clock-p v 1 head col inner ell (ts-factor-rising-env read hold prior)))
  (equal (ts-krd-bit v (ts-krd-bank ell) p (ts-row-state-after (ts-row-state-after prior read) hold))
     (ts-kcell-bit v (ts-krd-bank ell) p (ts-kport-index ell col (ts-krd-row head inner)) prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-cache-read-ports-events-match)
