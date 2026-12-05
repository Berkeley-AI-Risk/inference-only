(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fr-all-twelve-planes-use-the-fitted-thirty-two-read-lanes
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank *ts-fr-banks*) (booleanp high))
   (equal (svex-eval (ts-fr-q bank high t) env) (svex-eval (ts-fr-next bank high) env))))
  (equal (getpropc 'ts-fr-the-six-readers-address-the-current-row-and-hold-it-through-issue
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-fr-clock-p pc bank age row env) (member-equal age '(0 1)))
   (and (equal (svex-eval (ts-fr-enable bank high) env) (if (equal age 0) 1 0))
        (implies (equal age 0) (equal (svex-eval (ts-fr-base bank high) env) (* 32 row))))))
  (equal (getpropc 'ts-fr-a-qualified-read-loads-the-addressed-projection-plane
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-fr-clock-p pc bank 0 row env))
  (equal (svex-eval (ts-fr-q bank high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-fr-ram bank high) env)))))
  (equal (getpropc 'ts-fr-a-qualified-hold-keeps-the-projection-output
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-fr-clock-p pc bank 1 row env))
   (equal (svex-eval (ts-fr-q bank high t) env) (4vec-concat 32 (svex-eval (ts-fr-q bank high nil) env) 0))))
  (equal (getpropc 'ts-fr-two-fitted-clocks-deliver-the-selected-original-forty-bit-row
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-fr-clock-p pc bank 0 row read) (ts-fr-clock-p pc bank 1 row hold))
    (equal (svex-eval (ts-fr-output bank) issue) (ts-fr-word bank row prior)))))
  (equal (getpropc 'ts-fr-all-seven-trained-projection-macs-fetch-the-original-accumulator
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((bank (ts-fr-weight-bank pc)) (issue (ts-factor-rising-env hold next (ts-row-state-after prior read))))
 (implies (and (member-equal pc '(11 15 19 54 68 72 85)) (ts-fr-read-p pc bank row read hold prior))
   (equal (svex-eval (ts-mw-accumulator-input pc) issue) (ts-fr-word bank row prior)))))
  (equal (getpropc 'ts-fr-every-trained-scaling-division-fetches-its-signed-numerator-from-the-original-row
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((bank (ts-fr-weight-bank (1- pc))) (word (ts-fr-word bank row prior))
        (env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
  (implies (and (member-equal pc '(12 16 20 55 69 73 86)) (ts-fr-read-p pc bank row read hold prior) (unsigned-byte-p 40 word))
   (equal (svex-eval (ts-fd-numerator pc) env) (ts-pd-input-word word)))))
  (equal (getpropc 'ts-fr-the-seven-projection-dividers-store-the-rounded-original-accumulator
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((bank (ts-fr-weight-bank (1- pc))) (raw (ts-fr-word bank row prior)) (d (if (member-equal pc '(12 16)) 256 512))
     (start (ts-pr-fetch-state read hold prior)) (after (ts-row-replay (ts-qn-window-pins issue digits terminal held store) start))
     (written (svex-eval (ts-fd-dest pc nil) (ts-qn-env next after))))
  (implies (and (member-equal pc '(12 16 20 55 69 73 86)) (ts-fr-read-p pc bank row read hold prior)
       (unsigned-byte-p 40 raw) (ts-fd-window-p pc issue digits terminal held store start))
     (and (equal written (s14-div-result-word (ts-pd-input-word raw) d)) (unsigned-byte-p 64 written)
          (equal (logext 64 written) (acl2::s14-m1-op :div (logext 40 raw) d 0))))))
  (equal (getpropc 'ts-fr-the-gate-and-up-scaling-writes-come-from-the-original-physical-accumulator
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((bank (ts-fr-weight-bank (1- pc))) (gatep (ts-fc-gate-bank-p (1+ pc)))
        (raw (ts-gw-word gatep row prior)) (start (ts-pr-fetch-state read hold prior))
        (scaled (ts-row-replay (ts-qn-window-pins issue digits terminal held store) start)) (after (ts-mp-state-at 8 clips scaled)))
  (implies (and (member-equal pc '(69 73)) (unsigned-byte-p 40 raw) (ts-fr-read-p pc bank row read hold prior)
       (ts-fd-window-p pc issue digits terminal held store start) (ts-fc-window-p 8 (1+ pc) row clips scaled) (unsigned-byte-p 9 probe))
   (equal (ts-gw-word gatep probe after)
     (if (equal probe row) (loghead 40 (ts-pd-model-clip (ts-pd-model-scale raw))) (ts-gw-word gatep probe scaled))))))
  (equal (getpropc 'ts-fr-the-swiglu-product-reads-its-two-original-physical-operands
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
 (implies (and (ts-fr-read-p 78 :gate row read hold prior) (ts-fr-read-p 78 :up row read hold prior))
    (and (equal (svex-eval (ts-fr-output :gate) env) (ts-gw-word t row prior))
         (equal (svex-eval (ts-fr-output :up) env) (ts-gw-word nil row prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-row-memory-reads-events-match)
