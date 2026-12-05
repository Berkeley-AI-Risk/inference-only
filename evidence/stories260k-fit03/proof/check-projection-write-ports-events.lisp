(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ow-all-six-output-writers-have-the-correct-strobe-and-address
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-ow-clock-p pc age row env)
  (and (equal (svex-eval (ts-pv-enable nil) env) (if (equal age 7) 1 0))
       (implies (equal age 7) (equal (svex-eval (ts-ow-base nil) env) (* 32 row))))))
  (equal (getpropc 'ts-ow-all-six-projection-instructions-write-only-the-selected-row-of-both-banks
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)))
  (implies (and (booleanp high) (ts-qn-bits-p p) (ts-ow-clock-p pc age row env)
                (unsigned-byte-p 6 probe) (unsigned-byte-p 5 off))
   (equal (ts-ow-cell-bit high probe off (ts-row-state-after prior p))
          (if (and (equal age 7) (equal probe row)) (4vec-concat 1 (svex-eval (nth off (ts-ow-data high)) env) 0)
              (ts-ow-cell-bit high probe off prior))))))
  (equal (getpropc 'ts-ow-each-projection-writer-stores-the-full-forty-bit-result-and-preserves-other-cells
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (data (svex-eval (ts-head-score-word-form "head_score" 40) env))
        (store (and (equal age 7) (equal row probe))))
  (implies (and (ts-qn-bits-p p) (ts-ow-clock-p pc age row env) (unsigned-byte-p 6 probe))
     (equal (ts-addr-projection-word probe (ts-row-state-after prior p))
            (if store (4vec-concat 40 data 0) (ts-addr-projection-word probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-write-ports-events-match)
