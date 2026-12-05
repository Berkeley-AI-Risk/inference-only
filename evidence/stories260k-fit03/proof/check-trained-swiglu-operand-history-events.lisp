(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ft-the-fitted-scalar-latch-fetches-on-zero-and-holds-on-one
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-ft-read-p slot pc age env)
  (equal (svex-eval (ts-ft-reg slot t t) env) (svex-eval (ts-ft-reg slot (not (equal age 0)) nil) env))))
  (equal (getpropc 'ts-ft-intervening-instructions-keep-the-original-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ft-framed-p slot env) (unsigned-byte-p (ts-ft-width slot) (svex-eval (ts-ft-reg slot nil nil) env)))
      (equal (svex-eval (ts-ft-reg slot nil t) env) (svex-eval (ts-ft-reg slot nil nil) env))))
  (equal (getpropc 'ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp k) (natp j))
   (equal (ts-mp-state-at j (nthcdr k pins) (ts-mp-state-at k pins prior))
          (ts-mp-state-at (+ k j) pins prior))))
  (equal (getpropc 'ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp k) (natp j))
  (equal (ts-mp-env-at j (nthcdr k pins) (ts-mp-state-at k pins prior)) (ts-mp-env-at (+ k j) pins prior))))
  (equal (getpropc 'ts-ft-scalars-at-the-next-clock-read-the-actual-register-writes
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal slot '(:a :b :e)) (booleanp operand) (natp i) (ts-qn-bits-p (nth i pins)))
  (equal (svex-eval (ts-ft-reg slot operand nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-ft-reg slot operand t) (ts-mp-env-at i pins prior)))))
  (equal (getpropc 'ts-ft-fetch-and-hold-bring-the-original-scalar-to-arithmetic-issue
                   'acl2::untranslated-theorem nil (w state))
         '(let ((v (ts-ft-variable slot nil i pins prior)))
  (implies (and (member-equal slot '(:a :b :e)) (member-equal pc (ts-ft-readers slot)) (natp i)
     (unsigned-byte-p (ts-ft-width slot) v) (ts-qn-bits-p (nth i pins)) (ts-qn-bits-p (nth (1+ i) pins))
     (ts-factor-clock-p pc 0 (ts-mp-env-at i pins prior)) (ts-factor-clock-p pc 1 (ts-mp-env-at (1+ i) pins prior)))
    (and (equal (ts-ft-variable slot t (1+ i) pins prior) v) (equal (ts-ft-variable slot t (+ 2 i) pins prior) v)))))
  (equal (getpropc 'ts-ft-a-finite-span-of-nonwriters-preserves-the-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp k) (natp n) (ts-ft-framed-span-p n k slot pins prior)
     (unsigned-byte-p (ts-ft-width slot) (ts-ft-variable slot nil k pins prior)))
   (equal (ts-ft-variable slot nil (+ k n) pins prior) (ts-ft-variable slot nil k pins prior))))
  (equal (getpropc 'ts-ft-a-finite-span-of-nonwriters-preserves-every-feed-forward-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp gatep) (natp n) (unsigned-byte-p 9 probe) (ts-ft-ram-span-p n gatep pins prior))
   (equal (ts-gw-word gatep probe (ts-mp-state-at n pins prior)) (ts-gw-word gatep probe prior))))
  (equal (getpropc 'ts-ft-a-later-swiglu-read-sees-the-cell-from-the-beginning-of-the-row
                   'acl2::untranslated-theorem nil (w state))
         '(let ((gatep (equal bank :gate)) (st (ts-mp-state-at k pins prior)))
 (implies (and (member-equal bank '(:gate :up)) (natp k) (unsigned-byte-p 9 row) (ts-ft-ram-span-p k gatep pins prior)
     (ts-fr-read-p pc bank row (nth k pins) (nth (1+ k) pins) st))
    (equal (svex-eval (ts-fr-output bank) (ts-mp-env-at (+ 2 k) pins prior)) (ts-gw-word gatep row prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-swiglu-operand-history-events-match)
