(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-eb-the-fitted-embedding-reads-the-address-and-bank-of-the-requested-token-and-column
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((index (ts-eb-index env)) (bank (ts-wb-bank index)))
 (implies (and (ts-factor-clock-p 1 1 env) (ts-eb-coordinates-p env))
   (and (equal (svex-eval (ts-head-weight-read-address) env) (loghead 14 index))
        (equal (svex-eval (ts-head-weight-selector t) env) bank)
        (equal (svex-eval (ts-head-weight-port-enables) env) (ash 1 bank))))))
  (equal (getpropc 'ts-eb-the-embedding-rom-clock-delivers-the-signed-trained-word-at-issue
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-qn-env p prior)) (after (ts-factor-rising-env p q prior))
        (word (svex-eval (ts-head-arithmetic-field :weight) after))
        (token (svex-eval (ts-eb-token) before)) (row (svex-eval (ts-gain-row) before)))
 (implies (and (ts-qn-bits-p p) (ts-factor-clock-p 1 1 before) (ts-eb-coordinates-p before))
   (and (unsigned-byte-p 10 word)
        (equal (logext 10 word) (acl2::tp-read (list :rom :emb 0 token row) ram (acl2::stories260k-fixed-rom) tape))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-token-embedding-fetch-events-match)
