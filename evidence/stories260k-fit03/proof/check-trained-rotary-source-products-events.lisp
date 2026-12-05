(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rq-ports
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-rq-clock-p pc bank age row env) (member-equal age '(0 1)))
   (and (equal (svex-eval (ts-fr-enable bank high) env) (if (equal age 0) 1 0))
        (implies (equal age 0) (equal (svex-eval (ts-fr-base bank high) env) (* 32 row))))))
  (equal (getpropc 'ts-rq-a-qualified-read-loads-the-addressed-projection-plane
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-rq-clock-p pc bank 0 row env))
  (equal (svex-eval (ts-fr-q bank high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-fr-ram bank high) env)))))
  (equal (getpropc 'ts-rq-a-qualified-hold-keeps-the-projection-output
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-rq-clock-p pc bank 1 row env))
   (equal (svex-eval (ts-fr-q bank high t) env) (4vec-concat 32 (svex-eval (ts-fr-q bank high nil) env) 0))))
  (equal (getpropc 'ts-rq-the-eight-rotary-reads-deliver-the-original-even-or-odd-projection-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-rq-clock-p pc bank 0 row read) (ts-rq-clock-p pc bank 1 row hold))
    (equal (svex-eval (ts-fr-output bank) issue) (ts-fr-word bank row prior)))))
  (equal (getpropc 'ts-rq-both-operands-at-rotary-issue-come-from-the-original-read-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p)))
        (address (ts-rtr-model-address pc (svex-eval (ts-launch-observe :position) read) (svex-eval (ts-gain-row) read))))
 (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-rq-clock-p pc bank 0 index read) (ts-rq-clock-p pc bank 1 index hold)
               (ts-rtr-clock-p pc 0 read) (ts-rtr-clock-p pc 1 hold))
   (and (equal (svex-eval (ts-fr-output bank) issue) (ts-fr-word bank index prior))
        (equal (logext 16 (svex-eval (ts-rtr-q nil) issue)) (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape))))))
  (equal (getpropc 'ts-rp-issuing-the-rotary-sources-fills-both-physical-multipliers
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-rp-factor bank t) env)) (y (svex-eval (ts-rp-factor bank nil) env)))
 (implies (and (member-equal bank '(:q :k)) (ts-qn-bits-p p) (equal (svex-eval (ts-rp-enable bank) env) 1)
               (integerp x) (signed-byte-p 33 y))
        (ts-factor-latched-p x y next))))
  (equal (getpropc 'ts-rp-the-rotary-product-is-the-signed-projection-word-times-the-signed-rom-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-fr-output bank) env)) (y (svex-eval (ts-rtr-q nil) env)))
 (implies (and (member-equal bank '(:q :k)) (member-equal pc (ts-rp-sites bank)) (ts-qn-bits-p p)
               (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (ts-rp-values-p bank env))
  (equal (svex-eval (ts-norm-a "product" t) next) (loghead 64 (* (logext 40 x) (logext 16 y)))))))
  (equal (getpropc 'ts-rp-the-four-rotary-clocks-multiply-the-original-projection-and-original-model-coefficient
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior)) (st (ts-pr-fetch-state p q prior))
        (issue (ts-qn-env r st)) (product (ts-factor-rising-env r s st))
        (address (ts-rtr-model-address pc (svex-eval (ts-launch-observe :position) read) (svex-eval (ts-gain-row) read))))
 (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-qn-bits-p r)
               (ts-rq-clock-p pc bank 0 index read) (ts-rq-clock-p pc bank 1 index hold)
               (ts-rtr-clock-p pc 0 read) (ts-rtr-clock-p pc 1 hold)
               (member-equal pc (ts-rp-sites bank)) (ts-factor-clock-p pc 2 issue) (ts-factor-clock-p pc 3 product)
               (unsigned-byte-p 40 (ts-fr-word bank index prior)))
   (equal (svex-eval (ts-norm-a "product" t) product)
          (loghead 64 (* (logext 40 (ts-fr-word bank index prior))
                         (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-source-products-events-match)
