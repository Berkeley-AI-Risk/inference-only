(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-scd-the-score-division-issues-its-original-signed-numerator-and-fixed-positive-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-scd-request-p env) (ts-scd-operands-p env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-scd-issued field) env))))
  (equal (getpropc 'ts-scd-the-score-division-starts-the-signed-recurrence
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-norm-a "a_operand" nil) env)) (d (svex-eval 8388608 env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-scd-request-p env) (ts-scd-operands-p env)) (ts-qn-matches 0 x d next))))
  (equal (getpropc 'ts-scd-the-two-fetch-clocks-supply-the-original-numerator
                   'acl2::untranslated-theorem nil (w state))
         '(let ((raw (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env read prior))) (env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
  (implies (and (ts-scd-fetch-p read hold prior) (unsigned-byte-p 64 raw))
     (and (equal (svex-eval (ts-norm-a "a_operand" nil) env) raw) (ts-scd-operands-p env)))))
  (equal (getpropc 'ts-scd-the-divider-holds-the-rounded-score-quotient-at-the-store
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-norm-a "a_operand" nil) env)) (word (ts-qn-held-result store (ts-scd-retiring issue digits terminal held prior))))
   (implies (and (ts-scd-window-p issue digits terminal held store prior) (ts-scd-operands-p env))
     (and (equal word (s14-div-result-word x 8388608)) (unsigned-byte-p 64 word)
          (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate 8388608))))))))
  (equal (getpropc 'ts-scd-the-three-score-ram-planes-receive-the-rounded-quotient-bits
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-scd-retire-p env) (unsigned-byte-p 64 word) (member-equal plane '(0 1 2)))
  (equal (svex-eval (ts-row-pack-bits (ts-aw-data :score plane)) env)
         (loghead (ts-aw-plane-width nil plane) (logtail (ts-aw-plane-shift nil plane) word))))))
  (equal (getpropc 'ts-scd-scaling-clocks-outside-the-quotient-store-preserve-all-1024-score-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env pin prior)))
 (implies (and (member-equal pc '(44 45 46)) (not (and (equal pc 45) (equal age 127))) (ts-qn-bits-p pin)
      (ts-factor-clock-p pc age env) (ts-qa-clock-p env) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-row-state-after prior pin)) (ts-ard-word :score probe prior)))))
  (equal (getpropc 'ts-scd-the-rounded-quotient-replaces-exactly-the-addressed-forty-bit-score
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-qn-bits-p pin) (ts-qa-clock-p env) (ts-scd-retire-p env) (ts-aw-addr-p 45 head col 0 env)
               (unsigned-byte-p 64 word) (unsigned-byte-p 10 probe))
    (equal (ts-ard-word :score probe (ts-row-state-after prior pin))
       (if (equal probe (ts-ard-index :score head col 0)) (loghead 40 word) (ts-ard-word :score probe prior))))))
  (equal (getpropc 'ts-scd-the-original-numerator-divided-by-8388608-is-written-into-its-score-memory-row
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-pr-fetch-state read hold prior)) (last (ts-scd-retiring issue digits terminal held start))
        (env (ts-qn-env store last)) (raw (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env read prior))))
  (implies (and (ts-scd-fetch-p read hold prior) (unsigned-byte-p 64 raw)
       (ts-scd-window-p issue digits terminal held store start) (ts-qa-clock-p env)
       (ts-aw-addr-p 45 head col 0 env) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-row-state-after last store))
      (if (equal probe (ts-ard-index :score head col 0)) (loghead 40 (s14-div-result-word raw 8388608))
          (ts-ard-word :score probe last))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-score-scaling-division-events-match)
