(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-qm-nine-projection-instructions-update-only-one-row-on-the-eighth-edge
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qm-entry-p pc row col ell pos limit pins prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
     (if (and (equal bank (ts-qm-bank pc)) (equal row probe))
          (4vec-concat 40 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) 0)
          (ts-fr-word bank probe prior)))))
  (equal (getpropc 'ts-qm-each-query-key-and-value-mac-stores-its-trained-dot-product-step-and-preserves-all-other-cells
                   'acl2::untranslated-theorem nil (w state))
         '(let ((acc (ts-fr-word (ts-qm-bank pc) row prior)))
 (implies (and (member-equal pc '(11 15 19)) (ts-qm-entry-p pc row col ell pos limit pins prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe)
       (unsigned-byte-p 40 acc) (unsigned-byte-p 16 (ts-head-activation-column-word col prior)))
  (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
     (if (and (equal bank (ts-qm-bank pc)) (equal row probe))
          (loghead 40 (+ acc (ts-fw-increment pc ell row col ram tape prior))) (ts-fr-word bank probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-query-key-value-projection-retirements-events-match)
