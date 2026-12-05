(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kbus-the-second-cache-read-clock-retains-the-fetched-bank-selector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-kbus-read-p v head col inner ell r h prior)
  (equal (svex-eval (ts-kbus-select v nil) (ts-factor-rising-env h issue (ts-row-state-after prior r))) (ts-krd-bank ell))))
  (equal (getpropc 'ts-kbus-the-physical-cache-multiplexer-presents-all-sixteen-original-bits-at-issue
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-factor-rising-env h issue (ts-row-state-after prior r))))
 (implies (ts-kbus-read-p v head col inner ell r h prior)
   (equal (svex-eval (ts-kbus-mux v) env) (ts-kbus-source v (ts-krd-bank ell) (ts-kport-index ell col (ts-krd-row head inner)) 16 prior)))))
  (equal (getpropc 'ts-kbus-the-attention-dsp-input-is-the-sign-extended-sixteen-bit-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp v) (booleanp high) (ts-factor-clock-p (ts-krd-pc v) 2 env)
    (unsigned-byte-p 16 (svex-eval (ts-kbus-mux v) env)) (unsigned-byte-p 1 (svex-eval (ts-kbus-select v nil) env)))
   (equal (svex-eval (ts-factor-dsp high nil t) env) (loghead 36 (logext 16 (svex-eval (ts-kbus-mux v) env))))))
  (equal (getpropc 'ts-kbus-the-multiplier-captures-the-original-key-or-value-for-this-attention-head-and-position
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-state-after (ts-row-state-after prior r) h)) (env (ts-qn-env issue before))
        (word (ts-kbus-original v head col inner ell prior)))
  (implies (and (ts-kbus-read-p v head col inner ell r h prior) (ts-qn-bits-p issue) (ts-factor-clock-p (ts-krd-pc v) 2 env)
                (booleanp high) (unsigned-byte-p 16 word))
   (equal (svex-eval (ts-factor-dsp high nil nil) (ts-factor-rising-env issue next before)) (loghead 36 (logext 16 word))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-cache-to-multipliers-events-match)
