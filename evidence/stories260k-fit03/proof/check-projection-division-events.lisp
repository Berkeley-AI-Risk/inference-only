(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-pd-both-projection-divisions-initialize-each-physical-divider-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-pd-request-p pc env) (member-equal field '(:divisor :shift :q :remainder :sign :zero))
     (unsigned-byte-p 40 (svex-eval (ts-add-out nil) env)))
  (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-pd-issued field) env))))
  (equal (getpropc 'ts-pd-both-projection-divisions-store-the-completed-answer
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-pd-retire-p pc env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env)))
    (equal (svex-eval (ts-norm-a "a_q" t) env) (svex-eval (ts-qd-answer nil) env))))
  (equal (getpropc 'ts-pd-both-projection-requests-establish-the-signed-division-initial-state
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (raw (svex-eval (ts-add-out nil) env)) (x (ts-pd-input-word raw)))
  (implies (and (bitp rst) (bitp rx) (ts-pd-request-p pc env) (unsigned-byte-p 40 raw)) (ts-qn-matches 0 x 512 next))))
  (equal (getpropc 'ts-pd-retirement-copies-the-exact-quotient-to-the-clipping-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p pin) (ts-pd-retire-p pc (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
    (equal (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env next (ts-row-state-after prior pin))) (ts-qn-held-result pin prior))))
  (equal (getpropc 'ts-pd-the-complete-projection-division-writes-the-trained-rounded-quotient
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env issue prior)) (raw (svex-eval (ts-add-out nil) env)) (x (ts-pd-input-word raw)) (d 512)
        (issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (after (ts-row-state-after retiring store)) (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env future after))))
    (implies (and (ts-pd-window-p pc issue digits terminal held store prior)
                  (unsigned-byte-p 40 raw))
       (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d))))))))
  (equal (getpropc 'ts-pd-complete-division-and-saturation-write-the-trained-projection-result
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((raw (svex-eval (ts-add-out nil) (ts-qn-env issue prior)))
        (before (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior))
        (after (ts-mp-state-at 8 clips before)) (result (ts-pd-model-clip (ts-pd-model-scale raw))))
  (implies (and (member-equal pc '(55 86)) (ts-pd-window-p pc issue digits terminal held store prior)
      (ts-ps-window-p 8 (1+ pc) row clips before) (unsigned-byte-p 40 raw) (unsigned-byte-p 6 probe))
    (and (equal (ts-addr-projection-word probe after)
           (if (equal probe row) (loghead 40 result) (ts-addr-projection-word probe before)))
         (implies (equal probe row) (equal (logext 40 (ts-addr-projection-word probe after)) result))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-division-events-match)
