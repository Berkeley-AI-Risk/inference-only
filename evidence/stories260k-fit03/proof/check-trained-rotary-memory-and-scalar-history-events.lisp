(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rkeep-each-rotary-instruction-preserves-the-unwritten-projection-cell
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp n) (<= n (ts-ri-length pc)) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (ts-rkeep-cell-p pc row bank probe))
    (equal (ts-fr-word bank probe (ts-mp-state-at n pins prior)) (ts-fr-word bank probe prior))))
  (equal (getpropc 'ts-rkeep-each-rotary-instruction-preserves-the-unwritten-activations
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp n) (<= n (ts-ri-length pc)) (unsigned-byte-p 6 probe))
    (and (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)) (equal (ts-head-activation-column-word probe (ts-mp-state-at n pins prior)) (ts-head-activation-column-word probe prior)))))
  (equal (getpropc 'ts-rkeep-each-rotary-instruction-preserves-the-unwritten-b-or-c-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(let ((v (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at 0 pins prior))))
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp n) (<= n (ts-ri-length pc)) (booleanp b)
           (member-equal pc (ts-rr-scalar-sites b)) (unsigned-byte-p 64 v))
    (equal (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at n pins prior)) v))))
  (equal (getpropc 'ts-rkeep-the-original-rotation-history-supplies-every-instruction-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-ri-offset pc row)))
  (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit))
    (ts-ri-entry-p pc row ell pos limit (nthcdr k pins) (ts-mp-state-at k pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-memory-and-scalar-history-events-match)
