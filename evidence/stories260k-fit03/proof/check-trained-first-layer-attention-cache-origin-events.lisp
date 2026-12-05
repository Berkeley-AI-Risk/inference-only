(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vtc-the-first-layer-value-cache-at-accumulation-matches-its-original-trained-or-retained-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
               (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (unsigned-byte-p 3 inner))
   (equal (ts-kbus-original t head col inner 0 (ts-vnt-entry-state pos pins prior))
          (ts-kpage-reference t head col inner pos ram tape pins prior))))
  (equal (getpropc 'ts-vtc-the-original-cache-copy-and-earlier-causal-values-establish-the-complete-value-input-vector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
              (ts-vtc-earlier-values-defined-p pos (ts-mp-state-at 109464 pins prior)))
   (ts-vnt-values-defined-p pos (ts-vnt-entry-state pos pins prior))))
  (equal (getpropc 'ts-vtc-at-the-first-token-all-64-projection-lanes-are-determined-from-the-original-tape
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-vnt-end 0)) (st (ts-mp-state-at end pins prior))
        (lane (ts-ac-source-word nil column st)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 6 column)
      (ts-nc-live-window-p end pins prior))
   (and (unsigned-byte-p 16 lane) (equal lane (ts-vnt-lane column 0 ram tape pins prior))
        (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 0 0 limit) (nth end pins) st)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-first-layer-attention-cache-origin-events-match)
