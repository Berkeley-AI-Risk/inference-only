(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-pw-the-exponential-store-writes-exactly-one-32-bit-probability-row
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-head-score-word-form "head_score" 40) env)))
 (implies (and (ts-qn-bits-p pin) (ts-qa-clock-p env) (ts-aw-addr-p 48 head col 0 env)
               (unsigned-byte-p 31 word) (unsigned-byte-p 10 probe))
    (equal (ts-ard-word :prob probe (ts-row-state-after prior pin))
      (if (equal probe (logapp 7 col head)) word (ts-ard-word :prob probe prior))))))
  (equal (getpropc 'ts-pw-before-the-exponential-store-every-probability-row-retains-its-value
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env pin prior)))
 (implies (and (member-equal pc '(47 48 49)) (not (and (equal pc 48) (equal age 7))) (ts-qn-bits-p pin)
      (ts-factor-clock-p pc age env) (ts-qa-clock-p env) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :prob probe (ts-row-state-after prior pin)) (ts-ard-word :prob probe prior)))))
  (equal (getpropc 'ts-pw-sixteen-clocks-write-the-trained-exponential-of-the-original-score-difference-and-preserve-the-other-rows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior)
             (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :prob probe (ts-mp-state-at 16 pins prior))
      (if (equal probe (logapp 7 col head)) (ts-elu-ref (ts-esub-original head col prior)) (ts-ard-word :prob probe prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-probability-word-write-events-match)
