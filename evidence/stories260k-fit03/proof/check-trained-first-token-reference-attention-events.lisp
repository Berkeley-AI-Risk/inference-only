(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vtr-first-token-attention-lanes-agree-with-the-executed-reference-layer
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((st (ts-mp-state-at (ts-vnt-end 0) pins prior))
        (model (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 6 column)
       (ts-nc-live-window-p (ts-vnt-end 0) pins prior))
   (ts-pair-source-agrees-p 55 column st model tape))))
  (equal (getpropc 'ts-vtr-at-the-first-output-projection-the-whole-input-vector-is-the-reference-attention-vector
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-vnt-end 0)) (st (ts-mp-state-at end pins prior))
        (model (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p end pins prior))
    (and (ts-src-input-vector-agrees-p 55 st model tape)
         (ts-resreg-state-p (ts-outwalk-coordinate 55 0 0 0 limit) (nth end pins) st)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-first-token-reference-attention-events-match)
