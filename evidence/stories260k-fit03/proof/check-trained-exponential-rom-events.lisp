(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fe-the-eight-core-rom-banks-share-controls-and-the-authenticated-images
                   'acl2::untranslated-theorem nil (w state))
         '(implies (unsigned-byte-p 3 bank)
   (and (equal (svex-eval (ts-fe-raw bank t) env) (svex-eval (ts-fe-expected bank) env))
        (equal (ts-fe-base bank) (ts-fe-base 0)) (equal (ts-fe-ce bank) (ts-fe-ce 0))
        (equal (ts-fe-image bank) (ts-probability-image bank)))))
  (equal (getpropc 'ts-fe-the-enabled-core-bank-captures-its-trained-nibble
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 3 bank) (unsigned-byte-p 12 index) (equal (svex-eval (ts-fe-ce 0) env) 1)
              (equal (svex-eval (ts-fe-base 0) env) (* 4 index)))
    (equal (4vec-part-select 0 4 (svex-eval (ts-fe-raw bank t) env))
           (loghead 4 (logtail (* 4 index) (nth bank *ts-probability-images*))))))
  (equal (getpropc 'ts-fe-the-eight-captured-core-banks-return-the-trained-exponential
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 12 index) (equal (svex-eval (ts-fe-ce 0) env) 1)
               (equal (svex-eval (ts-fe-base 0) env) (* 4 index)))
   (equal (svex-eval (ts-exp-next-payload 0) env) (nth index (exp-words)))))
  (equal (getpropc 'ts-fe-attention-and-swiglu-issue-at-the-clamped-index
                   'acl2::untranslated-theorem nil (w state))
         '(let ((i (s14-exp-index-of (svex-eval (ts-fe-operand) env))))
  (implies (ts-fe-request-p pc env)
    (and (equal (svex-eval (ts-exp-field "endpoint_select_q" t) env) (if (equal i 4096) 1 0))
         (equal (svex-eval (ts-fe-ce 0) env) (if (equal i 4096) 0 1))
         (implies (not (equal i 4096)) (and (unsigned-byte-p 12 i) (equal (svex-eval (ts-fe-base 0) env) (* 4 i))))))))
  (equal (getpropc 'ts-fe-both-core-lookups-select-the-exact-trained-table-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-fe-request-p pc env)
   (equal (svex-eval (ts-fe-result t) env) (nth (s14-exp-index-of (svex-eval (ts-fe-operand) env)) (exp-words)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-exponential-rom-events-match)
