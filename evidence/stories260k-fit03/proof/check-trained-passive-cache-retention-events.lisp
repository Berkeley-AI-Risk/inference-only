(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kpass-a-passive-fitted-edge-preserves-every-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p pin) (ts-kpass-edge-p (ts-qn-env pin prior)) (booleanp v))
  (equal (ts-kbus-original v head col inner ell (ts-row-state-after prior pin))
         (ts-kbus-original v head col inner ell prior))))
  (equal (getpropc 'ts-kpass-a-passive-fitted-edge-retains-the-computed-cache-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p pin) (ts-kpass-edge-p (ts-qn-env pin prior))
               (ts-kframe-cache-prefix-agrees-p cached 0 prior ram tape))
    (ts-kframe-cache-prefix-agrees-p cached 0 (ts-row-state-after prior pin) ram tape)))
  (equal (getpropc 'ts-kpass-a-passive-append-preserves-the-fresh-reference-cache-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((out (ts-row-state-after prior pin)) (newtape (append tape (list word))))
 (implies (and (natp cached) (<= cached (len tape)) (ts-qn-bits-p pin) (ts-kpass-edge-p (ts-qn-env pin prior))
               (ts-kframe-cache-prefix-agrees-p cached 0 prior (ts-lpos-model-prefix cached 0 nil tape) tape))
    (ts-kframe-cache-prefix-agrees-p cached 0 out (ts-lpos-model-prefix cached 0 nil newtape) newtape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-passive-cache-retention-events-match)
