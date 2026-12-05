(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-midnorm-all-four-input-registers-capture-the-activation-and-trained-gain-or-the-scaling-operands
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-factor-arg (if gain 94 95) t) env)) (y (svex-eval (ts-factor-arg (if gain 94 95) nil) env)))
 (implies (and (booleanp gain) (ts-qn-bits-p p) (equal (svex-eval (ts-midnorm-guard gain) env) 1)
               (integerp x) (signed-byte-p 33 y))
        (ts-factor-latched-p x y next))))
  (equal (getpropc 'ts-midnorm-two-executed-clocks-compute-the-gain-or-scale-product-at-each-normalization
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)) (template (if gain 94 95)))
  (implies (and (booleanp gain) (member-equal pc (ts-midnorm-sites gain)) (ts-qn-bits-p p)
       (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (ts-factor-data-p template env)
       (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-norm-a "product" t) next)
        (loghead 64 (* (logext 47 (ts-factor-x-value template env)) (logext 33 (ts-factor-y-value template env))))))))
  (equal (getpropc 'ts-midnorm-a-trained-layer-gain-and-the-signed-activation-produce-the-physical-product
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-row-state-after (ts-row-state-after prior read) hold))
        (env (ts-qn-env issue start)) (next (ts-factor-rising-env issue multiply start))
        (x (svex-eval (ts-factor-x) env))
        (gain (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (member-equal pc '(6 63)) (ts-layer-gain-fetch-p pc ell row read hold prior) (ts-qn-bits-p issue)
     (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next)
     (unsigned-byte-p 16 x) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-norm-a "product" t) next) (loghead 64 (* (logext 16 x) gain))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-normalization-products-events-match)
