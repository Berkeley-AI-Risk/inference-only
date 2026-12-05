(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fd-the-eight-divide-instructions-initialize-the-physical-divider
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fd-request-p pc env) (ts-fd-operands-p pc env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-fd-issued pc field) env))))
  (equal (getpropc 'ts-fd-the-eight-divide-instructions-retire-the-quotient-to-their-designated-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-fd-retire-p pc env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env)))
   (equal (svex-eval (ts-fd-dest pc t) env) (svex-eval (ts-qd-answer nil) env))))
  (equal (getpropc 'ts-fd-the-request-starts-the-signed-division-on-its-actual-operands
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-fd-numerator pc) env)) (d (svex-eval (ts-fd-denominator pc) env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-fd-request-p pc env) (ts-fd-operands-p pc env)) (ts-qn-matches 0 x d next))))
  (equal (getpropc 'ts-fd-the-retiring-edge-copies-the-rounded-quotient-into-the-correct-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p pin) (ts-fd-retire-p pc (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
    (equal (svex-eval (ts-fd-dest pc nil) (ts-qn-env next (ts-row-state-after prior pin))) (ts-qn-held-result pin prior))))
  (equal (getpropc 'ts-fd-the-seven-projection-divisions-and-swiglu-division-write-the-reference-quotient
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-fd-numerator pc) env)) (d (svex-eval (ts-fd-denominator pc) env))
        (issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (after (ts-row-state-after retiring store)) (word (svex-eval (ts-fd-dest pc nil) (ts-qn-env future after))))
    (implies (and (ts-fd-window-p pc issue digits terminal held store prior)
                  (ts-fd-operands-p pc env))
       (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d))))))))
  (equal (getpropc 'ts-fd-feed-forward-division-and-clipping-write-the-model-integer
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-fd-numerator pc) env)) (d (svex-eval (ts-fd-denominator pc) env))
        (before (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior))
        (after (ts-mp-state-at 8 clips before)) (gatep (ts-fc-gate-bank-p (1+ pc)))
        (result (ts-pd-model-clip (ts-fd-model-div x d))))
  (implies (and (member-equal pc '(69 73 82)) (ts-fd-window-p pc issue digits terminal held store prior)
      (ts-fc-window-p 8 (1+ pc) row clips before) (ts-fd-operands-p pc env) (unsigned-byte-p 9 probe))
    (and (equal (ts-gw-word gatep probe after)
           (if (equal probe row) (loghead 40 result) (ts-gw-word gatep probe before)))
         (implies (equal probe row) (equal (logext 40 (ts-gw-word gatep probe after)) result))))))
  (equal (getpropc 'ts-fd-the-final-gate-write-matches-the-trained-swiglu-row
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env issue prior)) (rom (acl2::stories260k-fixed-rom))
        (g (acl2::tp-read (list :gate row) ram rom tape)) (u (acl2::tp-read (list :up row) ram rom tape))
        (e (acl2::s14-swiglu-exp g ram rom tape)) (block (acl2::s14-swiglu-block ell pos))
        (out (acl2::tp-run-block (acl2::tp-count block) block ram rom tape))
        (before (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior))
        (after (ts-mp-state-at 8 clips before)) (x (svex-eval (ts-fd-numerator 82) env)) (d (svex-eval (ts-fd-denominator 82) env)))
  (implies (and (unsigned-byte-p 8 row) (< row 172) (ts-fd-window-p 82 issue digits terminal held store prior)
       (ts-fc-window-p 8 83 row clips before) (ts-fd-operands-p 82 env)
       (equal (logext 64 x) (acl2::s14-swiglu-num g u e)) (equal d (acl2::s14-swiglu-den e)))
     (equal (logext 40 (ts-gw-word t row after)) (acl2::tp-read (list :gate row) out rom tape)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-divisions-and-swiglu-events-match)
