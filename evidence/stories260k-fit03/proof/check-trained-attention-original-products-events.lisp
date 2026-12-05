(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-adp-attention-issues-its-physical-accumulator-and-split-multiplier-inputs
                   'acl2::untranslated-theorem nil (w state))
         '(let ((x (ts-adp-source-value v acc env)))
 (implies (and (booleanp v) (booleanp acc) (booleanp high) (not (and acc high))
      (ts-factor-clock-p (ts-krd-pc v) 2 env) (ts-adp-sized-p v acc env))
   (equal (svex-eval (if acc (ts-norm-a "accumulator" t) (ts-factor-dsp high t t)) env)
          (cond (acc (loghead 64 x)) (high (loghead 27 (logext 21 (logtail 26 x)))) (t (loghead 26 x)))))))
  (equal (getpropc 'ts-adp-arithmetic-reads-the-original-query-probability-score-or-attention-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-ard-read-p (ts-adp-site v acc) (ts-krd-pc v) head col inner r h prior)
  (equal (svex-eval (ts-adp-port-word v acc) (ts-qn-env issue (ts-adp-before-issue r h prior)))
         (ts-adp-original v acc head col inner prior))))
  (equal (getpropc 'ts-adp-the-two-attention-accumulators-latch-the-original-signed-working-memory-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-adp-before-issue r h prior)) (word (ts-adp-original v t head col inner prior)))
 (implies (ts-adp-read-p v t head col inner r h issue prior)
   (equal (svex-eval (ts-norm-a "accumulator" nil) (ts-factor-rising-env issue next before)) (loghead 64 (logext (ts-adp-width v t) word))))))
  (equal (getpropc 'ts-adp-the-four-attention-clocks-multiply-the-original-query-and-key-or-probability-and-value
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-adp-before-issue r h prior)) (env (ts-factor-rising-env issue next before)))
  (implies (and (ts-adp-product-p v head col inner ell r h issue prior) (ts-factor-clock-p (ts-krd-pc v) 3 env))
   (equal (svex-eval (ts-norm-a "product" t) env) (ts-adp-product v head col inner ell prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-original-products-events-match)
