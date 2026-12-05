(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-elu-attention-lookup-loads-its-actual-operand-from-the-subtraction-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p p) (ts-factor-clock-p 48 0 (ts-qn-env p prior)) (unsigned-byte-p 64 (svex-eval (ts-gap-a nil) (ts-qn-env p prior))))
 (equal (svex-eval (ts-fe-operand) (ts-factor-rising-env p q prior)) (svex-eval (ts-gap-a nil) (ts-qn-env p prior)))))
  (equal (getpropc 'ts-elu-the-live-exponential-entry-determines-all-eight-clocks-and-the-following-sum-entry
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-elu-start-p head col ell pos limit pins prior) (natp n) (<= n 8))
   (ts-elu-live-p n head col ell pos limit (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-elu-the-last-exponential-clock-delivers-the-trained-exponential-of-the-original-operand
                   'acl2::untranslated-theorem nil (w state))
         '(let ((value (ts-elu-ref (svex-eval (ts-gap-a nil) (ts-mp-env-at 0 pins prior)))))
 (implies (ts-elu-start-p head col ell pos limit pins prior)
  (and (unsigned-byte-p 31 value)
       (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) value)
       (ts-aw-addr-p 48 head col 0 (ts-mp-env-at 7 pins prior)) (ts-qa-clock-p (ts-mp-env-at 7 pins prior))))))
  (equal (getpropc 'ts-elu-eight-exponential-clocks-restore-the-idle-lookup-at-the-same-head-and-position
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-elu-start-p head col ell pos limit pins prior)
  (ts-resreg-state-p (ts-eprob-point 49 0 head col ell pos limit) (nth 8 pins) (ts-mp-state-at 8 pins prior))))
  (equal (getpropc 'ts-elu-at-sixteen-clocks-the-original-score-difference-has-reached-the-trained-lookup-result
                   'acl2::untranslated-theorem nil (w state))
         '(let ((value (ts-elu-ref (ts-esub-original head col prior))))
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior))
   (and (unsigned-byte-p 31 value)
        (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 15 pins prior)) value)
        (ts-aw-addr-p 48 head col 0 (ts-mp-env-at 15 pins prior)) (ts-qa-clock-p (ts-mp-env-at 15 pins prior))
        (ts-resreg-state-p (ts-eprob-point 49 0 head col ell pos limit) (nth 16 pins) (ts-mp-state-at 16 pins prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-exponential-from-original-operand-events-match)
