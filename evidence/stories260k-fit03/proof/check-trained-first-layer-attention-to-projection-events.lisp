(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vnt-the-original-first-layer-tape-and-cached-values-determine-every-output-projection-lane
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-vnt-end pos)) (st (ts-mp-state-at end pins prior))
        (lane (ts-ac-source-word nil column st)))
  (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
       (ts-vnt-values-defined-p pos (ts-vnt-entry-state pos pins prior)) (unsigned-byte-p 6 column)
       (ts-nc-live-window-p end pins prior))
   (and (unsigned-byte-p 16 lane) (equal lane (ts-vnt-lane column pos ram tape pins prior))
     (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 0 pos limit) (nth end pins) st)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-first-layer-attention-to-projection-events-match)
