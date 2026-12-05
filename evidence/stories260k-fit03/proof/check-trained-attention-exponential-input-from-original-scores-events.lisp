(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-gap-each-trained-maximum-minus-causal-score-is-a-nonnegative-31-bit-integer
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp col) (natp pos) (<= col pos)) (unsigned-byte-p 31 (ts-gap-original head col pos ram tape pins prior))))
  (equal (getpropc 'ts-gap-the-physical-maximum-minus-score-agrees-with-the-original-tape-at-exponential-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((st (ts-mp-state-at (ts-gt-end pos) pins prior)))
 (implies (and (ts-gt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
  (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos))
  (equal (ts-gap-physical head col st) (ts-gap-original head col pos ram tape pins prior)))))
  (equal (getpropc 'ts-gap-the-first-token-supplies-zero-difference-in-every-head
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kwalk-tape-entry-p 0 limit pins prior tape) (ts-nc-live-window-p 111832 pins prior) (unsigned-byte-p 3 head))
 (equal (ts-gap-physical head 0 (ts-mp-state-at 111832 pins prior)) 0)))
  (equal (getpropc 'ts-esub-the-eight-live-subtraction-clocks-reach-the-exponential-instruction-for-the-same-score
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-esub-entry head col ell pos limit pins prior)
  (ts-resreg-state-p (ts-eprob-point 48 0 head col ell pos limit) (nth 8 pins) (ts-mp-state-at 8 pins prior))))
  (equal (getpropc 'ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (natp i) (< i 8))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p 47 i env) (ts-qa-clock-p env)
       (equal (svex-eval (ts-gain-row) env) head) (implies (bitp i) (ts-ard-clock-p :score 47 i head col 0 env))))))
  (equal (getpropc 'ts-esub-the-original-maximum-minus-score-reaches-the-exponential-operand-register
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
   (equal (svex-eval (ts-gap-a nil) (ts-mp-env-at 8 pins prior)) (ts-esub-original head col prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-exponential-input-from-original-scores-events-match)
