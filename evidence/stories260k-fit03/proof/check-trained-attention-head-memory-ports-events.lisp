(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ahead-all-88-physical-maximum-and-sum-bitplanes-have-the-mapped-single-address-update
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank '(:max :sum)) (natp bit) (< bit (ts-ahead-width bank)))
   (equal (ts-ahead-ram bank bit t) (ts-ahead-form bank bit))))
  (equal (getpropc 'ts-ahead-one-physical-head-register-file-write-changes-only-the-addressed-row
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (en (svex-eval (ts-ahead-enable bank) env)) (addr (svex-eval (ts-ahead-address bank) env)))
 (implies (and (member-equal bank '(:max :sum)) (natp bit) (< bit (ts-ahead-width bank)) (unsigned-byte-p 4 probe)
     (ts-qn-bits-p pin) (bitp en) (implies (equal en 1) (unsigned-byte-p 4 addr)))
   (equal (ts-ahead-bit bank bit probe (ts-row-state-after prior pin))
          (if (and (equal en 1) (equal probe addr)) (4vec-part-select 0 1 (svex-eval (ts-ahead-di bank bit) env))
            (ts-ahead-bit bank bit probe prior))))))
  (equal (getpropc 'ts-ahead-the-maximum-and-sum-ram-write-only-at-the-four-scheduled-stores-and-address-the-selected-head
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank '(:max :sum)) (ts-qa-clock-p env))
   (and (equal (svex-eval (ts-ahead-enable bank) env) (if (ts-ahead-write-p bank env) 1 0))
        (implies (and (ts-ahead-write-p bank env) (unsigned-byte-p 3 (svex-eval (ts-gain-row) env)))
          (equal (svex-eval (ts-ahead-address bank) env) (svex-eval (ts-gain-row) env))))))
  (equal (getpropc 'ts-ahead-the-entire-forty-eight-bit-maximum-or-forty-bit-sum-word-updates-only-for-the-selected-head
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (head (svex-eval (ts-gain-row) env)))
 (implies (and (member-equal bank '(:max :sum)) (ts-qa-clock-p env) (ts-qn-bits-p pin) (natp n) (<= n (ts-ahead-width bank))
          (unsigned-byte-p 4 probe) (implies (ts-ahead-write-p bank env) (unsigned-byte-p 3 head)))
   (equal (ts-ahead-word bank n probe (ts-row-state-after prior pin))
     (if (and (ts-ahead-write-p bank env) (equal probe head)) (ts-ahead-data bank n env) (ts-ahead-word bank n probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-head-memory-ports-events-match)
