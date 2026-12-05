(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lvalue-causal-model-pairs-give-the-reference-numerator-and-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(implies (natp n)
  (let* ((rom (acl2::stories260k-fixed-rom)) (pairs (acl2::s14-attention-model-pairs n 0 head inner ell ram rom tape)))
   (and (equal (acl2::s14-dot-scan pairs 0) (ts-lvalue-weighted n head inner ell ram tape))
        (equal (acl2::s14-probability-scan pairs 0) (ts-lprob-denominator n head ram tape))))))
  (equal (getpropc 'ts-lvalue-the-fitted-weighted-fold-encodes-the-executable-numerator
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 3 head)
               (unsigned-byte-p 3 inner) (unsigned-byte-p 7 pos) (natp n) (<= n (1+ pos)))
   (equal (ts-vdot-fold n head inner ell prior) (loghead 56 (ts-lvalue-weighted n head inner ell ram tape)))))
  (equal (getpropc 'ts-lvalue-the-executable-attention-ratio-has-the-fitted-widths
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (row (+ (* 8 head) inner))
        (out (acl2::tp-run-plan (nthcdr 5 (acl2::tp-attend ell pos)) ram rom tape))
        (word (acl2::tp-read (list :att row) out rom tape))
        (num (ts-lvalue-weighted (1+ pos) head inner ell ram tape))
        (den (ts-lprob-denominator (1+ pos) head ram tape)))
 (implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape)
               (unsigned-byte-p 3 ell) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner) (unsigned-byte-p 7 pos)
               (equal (acl2::tp-read (list :sum head) ram rom tape) 0))
   (and (unsigned-byte-p 38 den) (posp den) (signed-byte-p 56 num)
        (signed-byte-p 16 word) (equal word (acl2::s14-m1-op :div num den 0))))))
  (equal (getpropc 'ts-lvalue-matching-probabilities-and-cached-values-establish-all-physical-normalizer-inputs
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 7 pos))
   (and (ts-vdot-inputs-through 7 pos 7 ell pos prior) (ts-vns-heads-ready-p 8 prior))))
  (equal (getpropc 'ts-lvalue-at-projection-the-fitted-attention-lane-equals-the-executable-reference
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((n (+ (ts-vwalk-span pos) 8192)) (out (ts-mp-state-at n pins prior))
        (model (acl2::tp-run-plan (nthcdr 5 (acl2::tp-attend ell pos)) ram (acl2::stories260k-fixed-rom) tape))
        (head (logtail 3 column)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-nc-live-window-p n pins prior)
          (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 6 column)
          (equal (ts-rmodel-read :sum head ram tape) 0))
    (and (ts-pair-source-agrees-p 55 column out model tape)
         (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 ell pos limit) (nth n pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-attention-output-events-match)
