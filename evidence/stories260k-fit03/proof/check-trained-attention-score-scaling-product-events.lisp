(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-scm-the-mapped-multipliers-capture-the-signed-score-and-its-fixed-coefficient
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (word (svex-eval (ts-ard-bus :score) env)))
 (implies (and (ts-qn-bits-p p) (ts-factor-clock-p 44 2 env) (unsigned-byte-p 40 word))
   (ts-factor-latched-p (logext 40 word) 11585 (ts-factor-rising-env p q prior)))))
  (equal (getpropc 'ts-scm-the-mapped-product-register-receives-the-signed-score-times-11585
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)) (word (svex-eval (ts-ard-bus :score) env)))
 (implies (and (ts-qn-bits-p p) (ts-factor-clock-p 44 2 env) (ts-factor-clock-p 44 3 next) (unsigned-byte-p 40 word))
   (equal (svex-eval (ts-norm-a "product" t) next) (loghead 64 (* (logext 40 word) 11585))))))
  (equal (getpropc 'ts-scm-the-score-scaling-multiply-writes-11585-times-the-original-signed-score-after-eight-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (ts-ard-word :score (logapp 7 col head) prior)))
 (implies (ts-scm-window-p head col pins prior)
    (equal (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 8 pins prior)) (ts-scm-product word)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-score-scaling-product-events-match)
