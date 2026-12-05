(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-midram-a-qualified-bank-read-loads-the-actual-addressed-activation
                   'acl2::untranslated-theorem nil (w state))
         '(let ((col (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 6 col) (equal (svex-eval (ts-midram-enabled 0) env) 1))
    (equal (svex-eval (ts-x-out t) env) (4vec-part-select (* 16 col) 16 (svex-eval (ts-x-storage nil) env))))))
  (equal (getpropc 'ts-midram-a-qualified-hold-retains-all-sixteen-read-bits
                   'acl2::untranslated-theorem nil (w state))
         '(implies (equal (svex-eval (ts-midram-enabled 1) env) 1) (equal (svex-eval (ts-x-out t) env) (svex-eval (ts-x-out nil) env))))
  (equal (getpropc 'ts-midram-two-physical-clocks-deliver-the-addressed-ram-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q)
       (unsigned-byte-p 6 (svex-eval (ts-gain-row) read))
       (equal (svex-eval (ts-midram-enabled 0) read) 1)
       (equal (svex-eval (ts-midram-enabled 1) hold) 1))
     (equal (svex-eval (ts-factor-x) issue) (ts-x-word (svex-eval (ts-gain-row) read) prior)))))
  (equal (getpropc 'ts-midram-the-same-two-read-clocks-bring-the-addressed-activation-and-trained-coefficient-to-issue
                   'acl2::untranslated-theorem nil (w state))
         '(let ((issue (ts-factor-rising-env hold q (ts-row-state-after prior read))))
  (implies (ts-layer-gain-fetch-p pc ell row read hold prior)
    (and (equal (svex-eval (ts-factor-x) issue) (ts-x-word row prior))
      (unsigned-byte-p 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
      (equal (logext 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
          (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape))))))
  (equal (getpropc 'ts-midram-the-fitted-product-uses-the-original-row-in-activation-ram-and-the-fixed-layer-gain
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-row-state-after (ts-row-state-after prior read) hold)) (env (ts-qn-env issue start))
        (next (ts-factor-rising-env issue multiply start)) (x (ts-x-word row prior))
        (gain (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-layer-gain-fetch-p pc ell row read hold prior) (ts-qn-bits-p issue)
     (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next)
     (unsigned-byte-p 16 x) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-norm-a "product" t) next) (loghead 64 (* (logext 16 x) gain))))))
  (equal (getpropc 'ts-midram-the-attention-and-feed-forward-products-use-the-reference-activation-and-trained-gain
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-row-state-after (ts-row-state-after prior read) hold)) (env (ts-qn-env issue start))
        (next (ts-factor-rising-env issue multiply start)) (rom (acl2::stories260k-fixed-rom)))
  (implies (and (ts-ref-x-ram-agrees-p prior ram tape) (ts-layer-gain-fetch-p pc ell row read hold prior) (ts-qn-bits-p issue)
     (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-norm-a "product" t) next)
           (loghead 64 (* (acl2::tp-read (list :x row) ram rom tape)
                          (acl2::tp-read (ts-layer-gain-address pc ell row) ram rom tape)))))))
  (equal (getpropc 'ts-midram-the-physical-scalar-latch-is-held-on-every-live-root-gain-and-scale-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (member-equal pc *ts-midram-scalar-hold-sites*) (ts-qn-bits-p p) (ts-factor-clock-p pc age env)
          (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-rms-ss t nil) next) (svex-eval (ts-rms-ss t nil) env)))))
  (equal (getpropc 'ts-midram-from-the-row-entry-both-read-clocks-and-both-multiplier-clocks-compute-the-reference-product
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((first (ts-qn-env read prior)) (start (ts-row-state-after (ts-row-state-after prior read) hold))
        (env (ts-qn-env issue start)) (next (ts-factor-rising-env issue multiply start)) (rom (acl2::stories260k-fixed-rom)))
  (implies (and (ts-ref-x-ram-agrees-p prior ram tape) (ts-layer-gain-fetch-p pc ell row read hold prior) (ts-qn-bits-p issue)
     (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) first)))
    (equal (svex-eval (ts-norm-a "product" t) next)
       (loghead 64 (* (acl2::tp-read (list :x row) ram rom tape) (acl2::tp-read (ts-layer-gain-address pc ell row) ram rom tape)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-normalization-memory-operands-events-match)
