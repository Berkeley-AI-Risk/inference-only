(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ard-the-nine-query-score-probability-and-attention-planes-implement-the-mapped-read
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank *ts-ard-banks*) (member-equal plane (ts-ard-planes bank)))
   (equal (svex-eval (ts-ard-reg bank plane t) env) (svex-eval (ts-ard-next bank plane) env))))
  (equal (getpropc 'ts-ard-the-attention-memory-read-sites-use-the-scheduled-address-and-hold-it-for-issue
                   'acl2::untranslated-theorem nil (w state))
         '(let ((bank (ts-ard-bank site)))
  (implies (ts-ard-clock-p site pc age head col inner env)
   (and (equal (svex-eval (ts-ard-ce bank) env) (if (equal age 0) 1 0))
     (implies (equal age 0) (equal (svex-eval (ts-ard-base bank) env) (* (ts-ard-width bank) (ts-ard-index site head col inner))))))))
  (equal (getpropc 'ts-ard-the-two-read-clocks-supply-the-original-query-score-probability-or-attention-word
                   'acl2::untranslated-theorem nil (w state))
         '(let ((bk (ts-ard-bank site)) (env (ts-factor-rising-env h issue (ts-row-state-after prior r))))
 (implies (ts-ard-read-p site pc head col inner r h prior)
   (equal (svex-eval (ts-ard-bus bk) env) (ts-ard-word bk (ts-ard-index site head col inner) prior)))))
  (equal (getpropc 'ts-ard-original-query-is-the-trained-rotary-row
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-ard-word :q index prior) (ts-fr-word :q index prior)))
  (equal (getpropc 'ts-ard-the-attention-issue-clock-reads-the-original-trained-query-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-ard-read-p :query 43 head col inner r h prior)
   (equal (svex-eval (ts-ard-bus :q) (ts-factor-rising-env h issue (ts-row-state-after prior r)))
          (ts-fr-word :q (logapp 3 inner head) prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-working-memory-reads-events-match)
