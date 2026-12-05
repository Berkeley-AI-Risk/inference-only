(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vtf-the-first-token-attention-output-is-exactly-the-original-trained-value-vector
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-vnt-end 0)) (st (ts-mp-state-at end pins prior)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 6 column)
      (ts-nc-live-window-p end pins prior))
   (equal (ts-ac-source-word nil column st) (ts-vtf-first-model-word column ram tape)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-first-token-attention-values-events-match)
