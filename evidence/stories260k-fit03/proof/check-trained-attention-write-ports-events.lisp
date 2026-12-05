(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-aw-all-seven-attention-write-planes-implement-the-native-lane-update
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)))
   (equal (svex-eval (ts-aw-ram bank plane t) env) (svex-eval (ts-aw-expected bank plane) env))))
  (equal (getpropc 'ts-aw-only-the-seven-fast-or-slow-attention-stores-write-these-ram-banks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)) (ts-qa-clock-p env))
   (equal (svex-eval (ts-aw-enable bank plane) env) (if (ts-aw-write-p bank env) 1 0))))
  (equal (getpropc 'ts-aw-the-seven-physical-attention-stores-address-the-scheduled-memory-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((site (ts-aw-site pc)) (bank (ts-ard-bank site)))
 (implies (and (ts-aw-addr-p pc head col inner env) (member-equal plane (ts-ard-planes bank)))
   (equal (svex-eval (ts-aw-base bank plane) env) (* (ts-ard-width bank) (ts-ard-index site head col inner))))))
  (equal (getpropc 'ts-aw-every-physical-score-and-attention-data-input-bit-carries-the-corresponding-mac-bit
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp v) (member-equal plane (ts-ard-planes (if v :att :score)))
   (ts-factor-clock-p (ts-krd-pc v) 7 env) (unsigned-byte-p 64 (svex-eval (ts-mp-mac nil) env)))
   (equal (svex-eval (ts-aw-write-word v plane) env)
      (loghead (ts-aw-plane-width v plane) (logtail (ts-aw-plane-shift v plane) (svex-eval (ts-mp-mac nil) env))))))
  (equal (getpropc 'ts-aw-both-attention-dot-products-drive-the-original-three-word-result-address-and-strobe-onto-all-physical-write-ports
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((pc (ts-krd-pc v)) (site (ts-aw-site pc)) (bank (if v :att :score)) (env (ts-mp-env-at 7 pins prior)))
 (implies (and (ts-asum-window-p v head col inner ell pins prior) (ts-aw-addr-p pc head col inner env) (member-equal plane (ts-ard-planes bank)))
   (and (equal (svex-eval (ts-aw-enable bank plane) env) 1)
        (equal (svex-eval (ts-aw-base bank plane) env) (* (ts-ard-width bank) (ts-ard-index site head col inner)))
        (equal (svex-eval (ts-aw-write-word v plane) env)
               (loghead (ts-aw-plane-width v plane) (logtail (ts-aw-plane-shift v plane) (ts-asum-value v head col inner ell prior))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-write-ports-events-match)
