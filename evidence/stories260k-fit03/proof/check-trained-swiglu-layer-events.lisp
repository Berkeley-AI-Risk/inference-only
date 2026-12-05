(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fy-the-two-divider-operands-are-the-models-signed-numerator-and-positive-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (signed-byte-p 16 g) (signed-byte-p 16 u))
  (let* ((e (acl2::s14-swiglu-exp g ram (acl2::stories260k-fixed-rom) tape)) (gw (loghead 40 g)) (uw (loghead 40 u))
         (num (ts-fs-stage 79 gw uw)) (den (ts-fs-stage 81 gw uw)))
    (and (equal (logext 64 num) (acl2::s14-swiglu-num g u e))
         (unsigned-byte-p 64 num) (equal den (acl2::s14-swiglu-den e)) (unsigned-byte-p 63 den) (posp den)))))
  (equal (getpropc 'ts-fy-at-the-divider-issue-the-actual-ports-represent-the-trained-operations
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-mp-env-at 58 pins prior))
        (g (ts-fy-input t row ram tape)) (u (ts-fy-input nil row ram tape))
        (e (acl2::s14-swiglu-exp g ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-fs-run-p row pins prior) (ts-fy-entry-p row ram tape prior))
    (and (ts-fd-operands-p 82 env)
         (equal (logext 64 (svex-eval (ts-fd-numerator 82) env)) (acl2::s14-swiglu-num g u e))
         (equal (svex-eval (ts-fd-denominator 82) env) (acl2::s14-swiglu-den e))))))
  (equal (getpropc 'ts-fy-the-nine-fitted-instructions-write-the-trained-swiglu-activation-from-its-two-original-inputs
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-fy-preclip pins digits terminal held store prior)) (after (ts-mp-state-at 8 clips before))
        (word (ts-gw-word t row after)) (trained (ts-fy-model-cell row ell pos ram tape)))
   (implies (and (ts-fy-row-window-p row pins digits terminal held store clips prior) (ts-fy-entry-p row ram tape prior))
      (and (equal (logext 40 word) trained) (equal word (loghead 40 trained))))))
  (equal (getpropc 'ts-fl-the-complete-physical-row-only-replaces-its-own-gate-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((pre (ts-mp-state-at 58 pins prior)) (issue (nth 58 pins)) (divpins (ts-qn-window-pins issue digits terminal held store))
        (after (ts-mp-state-at 8 clips (ts-fy-preclip pins digits terminal held store prior))))
   (implies (and (booleanp gatep) (unsigned-byte-p 9 probe)
        (ts-fy-row-window-p row pins digits terminal held store clips prior) (ts-fy-entry-p row ram tape prior)
        (ts-fl-divider-pins-p divpins pre))
     (equal (ts-gw-word gatep probe after)
       (if (and gatep (equal probe row)) (loghead 40 (ts-fy-model-cell row ell pos ram tape)) (ts-gw-word gatep probe prior))))))
  (equal (getpropc 'ts-fz-a-run-of-rows-computes-the-visited-trained-gates-and-retains-all-other-inputs
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (natp row) (<= (+ row n) 172) (ts-fz-rows-p n row records prior)
               (ts-fz-inputs-p n row ram tape prior) (booleanp gatep) (unsigned-byte-p 9 probe))
  (equal (ts-gw-word gatep probe (ts-fz-finish n records prior))
    (if (and gatep (<= row probe) (< probe (+ row n))) (loghead 40 (ts-fy-model-cell probe ell pos ram tape))
        (ts-gw-word gatep probe prior)))))
  (equal (getpropc 'ts-fz-all-172-fitted-gate-outputs-equal-the-complete-trained-swiglu-block
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fz-rows-p 172 0 records prior) (ts-fz-inputs-p 172 0 ram tape prior)
               (unsigned-byte-p 8 probe) (< probe 172))
   (let ((after (ts-fz-finish 172 records prior)))
    (and (equal (ts-gw-word t probe after) (loghead 40 (ts-fy-model-cell probe ell pos ram tape)))
         (equal (ts-gw-word nil probe after) (ts-gw-word nil probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-swiglu-layer-events-match)
