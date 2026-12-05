(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fa-the-next-arithmetic-clock-sees-the-exponential-of-the-original-operand
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((issue (ts-qn-env p prior)) (after (ts-factor-rising-env p q prior))
        (i (s14-exp-index-of (svex-eval (ts-fe-operand) issue))) (result (svex-eval (ts-fe-result nil) after)))
  (implies (and (ts-qn-bits-p p) (ts-fe-request-p pc issue))
    (and (equal result (nth i (exp-words))) (unsigned-byte-p 31 result) (posp result) (<= result 1073741824)
         (bitp (svex-eval (ts-exp-field "endpoint_select_q" nil) after))))))
  (equal (getpropc 'ts-fa-the-exponential-enters-the-arithmetic-register-and-reaches-the-write-data
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-fa-active-p pc age env) (equal (svex-eval (ts-fa-data pc age t) env) (svex-eval (ts-fa-data pc age nil) env))))
  (equal (getpropc 'ts-fa-attention-and-swiglu-retire-the-exponential-of-the-original-signed-operand
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-mp-env-at 6 pins prior)) (word (ts-fa-word pins prior)))
  (implies (ts-fa-aligned-p 6 pc pins prior)
    (and (unsigned-byte-p 31 word)
     (equal (svex-eval (if (equal pc 76) (ts-fa-exp32 t) (ts-head-score-word-form "head_score" 40)) env) word)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-exponential-retirement-events-match)
