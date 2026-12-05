(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lcache-the-executable-score-entry-has-initialized-maxima-and-sums
                   'acl2::untranslated-theorem nil (w state))
         '(let ((entry (ts-lcache-reference-score-entry ell pos ram tape)))
   (and (ts-lprob-initial-reference-heads-p entry tape) (ts-latt-reference-sums-zero-p entry tape))))
  (equal (getpropc 'ts-lcache-the-fitted-score-entry-has-the-executable-query-and-causal-key-words
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 109456 pins prior)) (entry (ts-lcache-reference-score-entry ell pos ram tape)))
  (implies (ts-lcache-initial-pages-p ell pos limit pins prior ram tape)
    (ts-latt-score-inputs-agree-p ell pos out entry tape))))
  (equal (getpropc 'ts-lcache-the-fitted-score-entry-has-the-executable-causal-value-words
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 109456 pins prior)) (entry (ts-lcache-reference-score-entry ell pos ram tape)))
  (implies (ts-lcache-initial-pages-p ell pos limit pins prior ram tape)
    (ts-lprob-values-agree-p ell pos out entry tape))))
  (equal (getpropc 'ts-lcache-the-fitted-score-entry-retains-the-executable-residual
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 109456 pins prior)) (entry (ts-lcache-reference-score-entry ell pos ram tape)))
  (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
    (ts-ref-x-ram-agrees-p out entry tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-cache-to-score-events-match)
