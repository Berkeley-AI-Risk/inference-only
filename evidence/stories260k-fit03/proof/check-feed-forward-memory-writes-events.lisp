(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-gw-gate-and-up-instructions-write-at-retirement-to-the-addressed-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp gatep) (booleanp high) (ts-gw-clock-p gatep pc age row env))
  (and (equal (svex-eval (ts-gw-enable gatep high) env) (if (equal age 7) 1 0))
       (implies (equal age 7) (equal (svex-eval (ts-gw-base gatep high) env) (* 32 row))))))
  (equal (getpropc 'ts-gw-a-thirty-two-lane-write-replaces-just-the-addressed-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 9 probe) (equal (len lanes) 32)
               (equal (svex-eval base env) (* 32 row)))
  (equal (4vec-concat 32 (4vec-part-select (* 32 probe) 32 (svex-eval (ts-row-install-lanes 32 base lanes old) env)) 0)
         (4vec-concat 32 (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env)
           (4vec-part-select (* 32 probe) 32 (svex-eval old env))) 0))))
  (equal (getpropc 'ts-gw-the-gate-and-up-writers-install-the-full-forty-bit-result-and-preserve-all-other-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (data (svex-eval (ts-head-score-word-form "head_score" 40) env))
        (store (and (equal age 7) (equal row probe))))
  (implies (and (ts-qn-bits-p p) (booleanp gatep) (ts-gw-clock-p gatep pc age row env) (unsigned-byte-p 9 probe))
     (equal (ts-gw-word gatep probe (ts-row-state-after prior p))
            (if store (4vec-concat 40 data 0) (ts-gw-word gatep probe prior))))))
  (equal (getpropc 'ts-gw-only-the-designated-instructions-can-change-a-feed-forward-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (implies (and (booleanp gatep) (ts-qn-bits-p p) (unsigned-byte-p 9 probe) (unsigned-byte-p 8 pc) (not (member-equal pc (ts-gw-writers gatep))))
    (equal (ts-gw-word gatep probe (ts-row-state-after prior p)) (ts-gw-word gatep probe prior)))))
  (equal (getpropc 'ts-gw-the-gate-vector-consumed-by-the-final-projection-is-the-low-sixteen-bits-of-this-bank
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-ac-source-word t row prior) (4vec-concat 16 (ts-gw-word t row prior) 0)))))

(in-package "ACL2")
(value-triple :sampled-fitted-feed-forward-memory-writes-events-match)
