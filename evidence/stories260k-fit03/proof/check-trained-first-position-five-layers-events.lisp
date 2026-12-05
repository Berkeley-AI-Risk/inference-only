(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lpos0-a-live-first-token-layer-needs-only-the-matching-activation-and-normalizer-entry
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lpos0-entry-p ell limit pins prior ram tape)
                (ts-nc-live-window-p (ts-lfront-layer-clock 0) pins prior))
   (ts-lfront-complete-layer-entry-p ell 0 limit pins prior ram tape)))
  (equal (getpropc 'ts-lpos0-a-reached-first-token-layer-supplies-the-next-executable-activation
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clock (ts-lfront-layer-clock 0)) (out (ts-mp-state-at clock pins prior))
        (ref (acl2::tp-run-plan (acl2::tp-layer ell 0) ram (acl2::stories260k-fixed-rom) tape)))
 (implies (and (ts-lpos0-entry-p ell limit pins prior ram tape)
                (ts-nc-live-window-p clock pins prior) (< ell 4))
    (ts-lpos0-entry-p (1+ ell) limit (nthcdr clock pins) out ref tape))))
  (equal (getpropc 'ts-lpos0-every-first-token-layer-prefix-agrees-with-the-executable-activation
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (* (ts-lfront-layer-clock 0) n))
        (logical (acl2::s14-run-layer-prefix n ell 0 ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (natp n) (natp ell) (< (+ ell n) 5)
                (ts-lpos0-entry-p ell limit pins prior ram tape) (ts-nc-live-window-p k pins prior))
   (ts-lpos0-entry-p (+ ell n) limit (nthcdr k pins) (ts-mp-state-at k pins prior) logical tape))))
  (equal (getpropc 'ts-lpos0-the-original-tape-reaches-the-first-matching-normalizer-in-520-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 520 pins prior)) (embedded (ts-qjoin-embedded 0 ram tape)))
  (implies (and (ts-ed-entry-p 0 limit pins prior) (ts-dual-lut-ready-p prior)
           (unsigned-byte-p 9 (nth 0 tape)) (equal (ts-ti-word 0 prior) (nth 0 tape)))
   (ts-lpos0-entry-p 0 limit (nthcdr 520 pins) out embedded tape))))
  (equal (getpropc 'ts-lpos0-the-original-tape-reaches-the-fifth-layer-with-the-executable-activation
                   'acl2::untranslated-theorem nil (w state))
         '(let ((n (ts-lpos0-fifth-normalizer-clock)))
 (implies (and (ts-lpos0-tape-p limit pins prior tape) (ts-nc-live-window-p n pins prior))
   (ts-lpos0-entry-p 4 limit (nthcdr n pins) (ts-mp-state-at n pins prior) (ts-lpos0-fifth-layer-entry ram tape) tape))))
  (equal (getpropc 'ts-lpos0-the-first-token-reaches-the-fifth-projection-with-the-executable-input-vectors
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((when (ts-lpos0-fifth-projection-clock)) (out (ts-mp-state-at when pins prior))
        (ref (ts-fj-layer-state 24 4 0 (ts-lpos0-fifth-layer-entry ram tape) tape)))
  (implies (and (ts-lpos0-tape-p limit pins prior tape)
                (ts-nc-live-window-p (ts-lpos0-fifth-layer-end-clock) pins prior))
   (and (ts-ref-x-ram-agrees-p out ref tape) (ts-src-input-vector-agrees-p 55 out ref tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 0 limit) (nth when pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-first-position-five-layers-events-match)
