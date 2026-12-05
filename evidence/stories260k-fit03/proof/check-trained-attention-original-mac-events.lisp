(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-asum-the-attention-accumulation-and-hold-clocks-implement-the-full-sixty-four-bit-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
 (implies (and (booleanp v) (member-equal stage '(:acc :add :hold5 :hold6)) (ts-qn-bits-p p)
     (ts-factor-clock-p (ts-krd-pc v) (ts-asum-age stage) env) (ts-asum-data-p stage env))
  (equal (svex-eval (ts-asum-act stage nil) next)
         (if (eq stage :add) (loghead 64 (+ (svex-eval (ts-norm-a "accumulator" nil) env) (svex-eval (ts-norm-a "product" nil) env)))
           (svex-eval (ts-asum-act stage nil) env))))))
  (equal (getpropc 'ts-asum-the-complete-attention-dot-product-step-at-store-uses-all-three-original-words
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-asum-window-p v head col inner ell pins prior)
   (equal (svex-eval (ts-mp-mac nil) (ts-mp-env-at 7 pins prior)) (ts-asum-value v head col inner ell prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-original-mac-events-match)
