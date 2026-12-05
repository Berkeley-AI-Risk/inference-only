(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-padd-the-eight-live-sum-clocks-reach-the-next-score-or-the-value-sweep
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-padd-entry head col ell pos limit pins prior)
  (ts-resreg-state-p (ts-padd-next-cell head col ell pos limit) (nth 8 pins) (ts-mp-state-at 8 pins prior))))
  (equal (getpropc 'ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (natp i) (< i 8))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p 49 i env) (ts-qa-clock-p env)
       (equal (svex-eval (ts-gain-row) env) head) (implies (bitp i) (ts-ard-clock-p :probability 49 i head col 0 env))))))
  (equal (getpropc 'ts-padd-the-original-sum-and-probability-words-determine-the-retired-addition
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-padd-entry head col ell pos limit pins prior) (ts-padd-inputs head col prior))
   (equal (ts-ahead-data :sum 40 (ts-mp-env-at 7 pins prior)) (ts-padd-original head col prior))))
  (equal (getpropc 'ts-padd-the-eight-addition-clocks-update-the-selected-head-sum-and-preserve-all-other-head-words
                   'acl2::untranslated-theorem nil (w state))
         '(let ((width (ts-ahead-width bank)))
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (ts-padd-inputs head col prior) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at 8 pins prior))
      (if (and (eq bank :sum) (equal probe head)) (ts-padd-original head col prior) (ts-ahead-word bank width probe prior))))))
  (equal (getpropc 'ts-padd-the-exponential-sum-is-exact-on-the-full-causal-range
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp terms) (< terms 128) (natp sum) (<= sum (* terms 1073741824))
      (posp probability) (<= probability 1073741824))
   (and (equal (ts-padd-word sum probability) (+ sum probability))
        (posp (ts-padd-word sum probability))
        (<= (ts-padd-word sum probability) (* (1+ terms) 1073741824))
        (signed-byte-p 40 (ts-padd-word sum probability)))))
  (equal (getpropc 'ts-pcell-the-24-live-clocks-update-only-the-selected-head-sum-by-adding-the-trained-exponential
                   'acl2::untranslated-theorem nil (w state))
         '(let ((width (ts-ahead-width bank)) (value (ts-elu-ref (ts-esub-original head col prior))))
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior)
   (unsigned-byte-p 40 (ts-ahead-word :sum 40 head prior)) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
 (equal (ts-ahead-word bank width probe (ts-mp-state-at 24 pins prior))
  (if (and (eq bank :sum) (equal probe head))
      (ts-padd-word (ts-ahead-word :sum 40 head prior) value)
      (ts-ahead-word bank width probe prior))))))
  (equal (getpropc 'ts-pcell-a-single-24-clock-entry-advances-to-the-next-causal-score-or-the-value-sweep
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
 (ts-resreg-state-p (ts-padd-next-cell head col ell pos limit) (nth 24 pins) (ts-mp-state-at 24 pins prior))))
  (equal (getpropc 'ts-pcell-the-24-clock-body-updates-only-the-selected-probability-from-the-original-score-difference
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :prob probe (ts-mp-state-at 24 pins prior))
      (if (equal probe (logapp 7 col head)) (ts-elu-ref (ts-esub-original head col prior)) (ts-ard-word :prob probe prior)))))
  (equal (getpropc 'ts-pcell-all-24-clocks-preserve-every-scaled-score-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at 24 pins prior)) (ts-ard-word :score probe prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-probability-sum-store-events-match)
