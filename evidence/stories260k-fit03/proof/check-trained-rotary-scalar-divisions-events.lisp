(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rd-the-four-rotary-divisions-initialize-the-physical-divider
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rd-request-p pc env) (ts-rd-operands-p pc env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-rd-issued pc field) env))))
  (equal (getpropc 'ts-rd-the-four-rotary-divisions-retire-the-quotient-to-their-designated-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rd-retire-p pc env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env)))
   (equal (svex-eval (ts-rd-dest pc t) env) (svex-eval (ts-qd-answer nil) env))))
  (equal (getpropc 'ts-rd-the-request-starts-the-signed-division-on-its-actual-operands
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-rd-numerator pc) env)) (d (svex-eval 16384 env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-rd-request-p pc env) (ts-rd-operands-p pc env)) (ts-qn-matches 0 x d next))))
  (equal (getpropc 'ts-rd-the-retiring-edge-copies-the-rounded-quotient-into-the-correct-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p pin) (ts-rd-retire-p pc (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
    (equal (svex-eval (ts-rd-dest pc nil) (ts-qn-env next (ts-row-state-after prior pin))) (ts-qn-held-result pin prior))))
  (equal (getpropc 'ts-rd-the-four-rotary-divisions-write-the-reference-quotient
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-rd-numerator pc) env)) (d (svex-eval 16384 env))
        (issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (after (ts-row-state-after retiring store)) (word (svex-eval (ts-rd-dest pc nil) (ts-qn-env future after))))
    (implies (and (ts-rd-window-p pc issue digits terminal held store prior)
                  (ts-rd-operands-p pc env))
       (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d))))))))
  (equal (getpropc 'ts-rd-read-and-hold-deliver-the-original-rotary-numerator-at-issue
                   'acl2::untranslated-theorem nil (w state))
         '(let ((raw (svex-eval (ts-rd-dest pc nil) (ts-qn-env read prior))) (env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
  (implies (and (ts-rd-fetch-p pc read hold prior) (unsigned-byte-p 64 raw))
     (and (equal (svex-eval (ts-rd-numerator pc) env) raw) (ts-rd-operands-p pc env)))))
  (equal (getpropc 'ts-rd-the-rotary-divisions-write-the-original-scalar-rounded-by-16384
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-pr-fetch-state read hold prior)) (raw (svex-eval (ts-rd-dest pc nil) (ts-qn-env read prior)))
    (after (ts-row-replay (ts-qn-window-pins issue digits terminal held store) start)) (word (svex-eval (ts-rd-dest pc nil) (ts-qn-env future after))))
 (implies (and (ts-rd-fetch-p pc read hold prior) (unsigned-byte-p 64 raw) (ts-rd-window-p pc issue digits terminal held store start))
    (and (equal word (s14-div-result-word raw 16384)) (unsigned-byte-p 64 word)
     (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 raw)) (list :immediate 16384))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-scalar-divisions-events-match)
