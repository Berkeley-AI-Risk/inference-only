(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vnd-the-divider-word-is-the-sign-extension-of-the-attention-bus
                   'acl2::untranslated-theorem nil (w state))
         '(implies (integerp (svex-eval (ts-vnd-raw-numerator) env))
  (equal (svex-eval (ts-vnd-word) env)
         (loghead 64 (logext 56 (svex-eval (ts-vnd-raw-numerator) env))))))
  (equal (getpropc 'ts-vnd-issue-latches-the-signed-attention-magnitude-and-positive-head-sum
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vnd-request-p env) (ts-vnd-operands-p env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-vnd-issued field) env))))
  (equal (getpropc 'ts-vnd-issue-starts-the-signed-attention-division
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-vnd-word) env)) (d (svex-eval (ts-vnd-denominator) env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-vnd-request-p env) (ts-vnd-operands-p env)) (ts-qn-matches 0 x d next))))
  (equal (getpropc 'ts-vnd-the-two-fetch-clocks-deliver-the-original-attention-word-and-the-corresponding-head-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-factor-rising-env h issue (ts-row-state-after prior r)))
        (den (ts-ahead-word :sum 40 (logtail 3 row) prior)))
  (implies (and (ts-ard-read-p :normalize 52 row 0 0 r h prior)
                (ts-hraw-read-p 52 row r h prior)
                (unsigned-byte-p 40 den))
     (and (equal (svex-eval (ts-ard-bus :att) env) (ts-ard-word :att row prior))
          (equal (svex-eval (ts-hraw-q :sum nil) env) den)))))
  (equal (getpropc 'ts-vnd-the-divider-holds-the-rounded-attention-quotient-at-the-store
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-vnd-word) env)) (d (svex-eval (ts-vnd-denominator) env)) (word (ts-qn-held-result store (ts-vnd-retiring issue digits terminal held prior))))
   (implies (and (ts-vnd-window-p issue digits terminal held store prior) (ts-vnd-operands-p env))
     (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
          (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-normalization-division-events-match)
