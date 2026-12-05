(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-middiv-the-three-normalization-requests-initialize-the-physical-divider
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-middiv-clock-p pc nil env) (ts-middiv-operands-p env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-middiv-issued field) env))))
  (equal (getpropc 'ts-middiv-retirement-places-the-rounded-result-in-the-scalar-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-middiv-clock-p pc t env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env)))
   (equal (svex-eval (ts-norm-a "a_q" t) env) (svex-eval (ts-qd-answer nil) env))))
  (equal (getpropc 'ts-middiv-the-request-starts-the-signed-division-on-its-actual-operands
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-div-source :a) env)) (d (svex-eval (ts-div-source :den) env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-middiv-clock-p pc nil env) (ts-middiv-operands-p env)) (ts-qn-matches 0 x d next))))
  (equal (getpropc 'ts-middiv-the-retiring-edge-copies-the-rounded-quotient-into-the-correct-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p pin) (ts-middiv-clock-p pc t (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
    (equal (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env next (ts-row-state-after prior pin))) (ts-qn-held-result pin prior))))
  (equal (getpropc 'ts-middiv-the-normalization-divisions-write-the-reference-quotient
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-div-source :a) env)) (d (svex-eval (ts-div-source :den) env))
        (issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (after (ts-row-state-after retiring store)) (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env future after))))
    (implies (and (ts-middiv-window-p pc issue digits terminal held store prior)
                  (ts-middiv-operands-p env))
       (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d))))))))
  (equal (getpropc 'ts-middiv-the-layer-normalizer-divides-the-original-activation-times-its-trained-gain
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((den (ts-mp-at 0 (ts-mp-den t nil))) (scaled (ts-middiv-scaled base ell row ram tape))
        (entry (ts-mp-state-at 18 pins prior)) (issue (nth 18 pins))
        (out (ts-middiv-quotient-state pins digits terminal held store prior))
        (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env future out))))
  (implies (and (ts-layer-gain-fetch-p base ell row (nth 0 pins) (nth 1 pins) prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (ts-midseq-row-prefix-p base pins prior) (posp den) (unsigned-byte-p 47 den)
       (ts-middiv-window-p (+ 2 base) issue digits terminal held store entry))
    (and (unsigned-byte-p 64 word)
       (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate scaled) (list :immediate den))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-normalization-quotient-events-match)
