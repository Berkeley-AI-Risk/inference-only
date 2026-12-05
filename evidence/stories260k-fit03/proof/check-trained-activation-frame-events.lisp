(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe)
          (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)))
          (not (member-equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) *ts-ret-x-writers*)))
     (equal (ts-x-word probe (ts-row-state-after prior p)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-ret-only-six-instructions-can-overwrite-a-defined-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (pc (svex-eval (ts-launch-observe :pc) env)))
 (implies (and (ts-qn-bits-p p) (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-den-writers*))
               (unsigned-byte-p 48 (ts-rad-value p prior)))
    (equal (ts-rad-value q (ts-row-state-after prior p)) (ts-rad-value p prior)))))
  (equal (getpropc 'ts-ret-the-divisor-fetched-for-each-column-is-the-row-entry-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pins (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-run-contacts-p pins prior)
       (ts-nw-aligned-p 0 row pos (car pins) prior) (unsigned-byte-p 48 (ts-ret-den-value prior)))
     (equal (ts-mp-denominator parts prior) (ts-ret-den-value prior)))))
  (equal (getpropc 'ts-ret-each-normalized-row-uses-the-entry-x-word-gain-and-common-divisor
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
          (ts-ret-record-p record prior) (ts-nw-aligned-p 0 row pos (ts-ret-first-pin record) prior)
          (unsigned-byte-p 16 (ts-x-word row prior)) (posp (ts-ret-den-value prior)) (unsigned-byte-p 47 (ts-ret-den-value prior)))
    (equal (ts-head-activation-column-word probe (ts-nw-next record prior))
      (if (equal probe row) (ts-x-normalized-word row prior (ts-ret-den-value prior)) (ts-head-activation-column-word probe prior)))))
  (equal (getpropc 'ts-ret-all-sixty-four-trained-normalization-results-reach-the-vocabulary-frame
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-ret-after 64 records prior)))
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe) (ts-ret-eligible 64 records pos future prior))
    (and (equal (ts-head-activation-column-word probe after) (ts-x-normalized-word probe prior (ts-ret-den-value prior)))
         (equal (ts-body-state (ts-qn-env future after)) (list 1 0 98 0 0 0 0 0 pos pos))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-activation-frame-events-match)
