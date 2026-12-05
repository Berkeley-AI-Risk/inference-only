(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-matrix-div-the-five-fixed-divisors-use-the-reference-128-clock-instruction
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-matrix-div-domain pc row ell pos limit) (unsigned-byte-p 7 age)) (ts-ds-model-step pc age row ell pos limit)))
  (equal (getpropc 'ts-matrix-div-one-live-clock-advances-the-division-and-preserves-its-fault-and-engine-invariants
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
 (implies (and (ts-matrix-div-domain pc row ell pos limit) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
       (ts-ds-aligned-p pc age row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
    (and (ts-engine-ready-p env) (ts-factor-clock-p pc age env) (ts-ds-aligned-p pc (1+ age) row ell pos limit next)))))
  (equal (getpropc 'ts-matrix-div-one-division-entry-determines-the-entire-clock-history
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp age) (natp stop) (<= stop 128) (equal (+ age (len pins)) stop)
       (ts-matrix-div-domain pc row ell pos limit) (ts-clearing-clock-pins-p pins prior)
       (ts-ds-aligned-p pc age row ell pos limit (ts-qn-env (car (append pins future)) prior)))
    (and (ts-matrix-div-pin-history-p pc age row pins prior)
         (ts-ds-aligned-p pc stop row ell pos limit (ts-qn-env (car future) (ts-row-replay pins prior))))))
  (equal (getpropc 'ts-matrix-div-split-clock-history-at-a-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(implies (natp slot)
   (equal (ts-matrix-div-pin-history-p pc slot row (append pins tail) prior)
      (and (ts-matrix-div-pin-history-p pc slot row pins prior)
           (ts-matrix-div-pin-history-p pc (+ slot (len pins)) row tail (ts-row-replay pins prior))))))
  (equal (getpropc 'ts-matrix-div-the-running-and-hold-subwindows-have-the-required-controls
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp slot) (ts-matrix-div-pin-history-p pc slot row pins prior))
  (and (implies (and (<= 3 slot) (<= (+ slot (len pins)) 66)) (ts-qn-running-pins-p pins prior))
       (implies (and (<= 67 slot) (<= (+ slot (len pins)) 127)) (ts-qn-held-pins-p pins prior)))))
  (equal (getpropc 'ts-matrix-div-the-126-clocks-of-division-satisfy-the-complete-window
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal (len digits) 63) (equal (len held) 60) (member-equal pc '(12 16 20 69 73))
               (implies (equal pc 55) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-qn-env issue prior))))
               (ts-matrix-div-pin-history-p pc 2 row (ts-qn-window-pins issue digits terminal held store) prior))
          (ts-fd-window-p pc issue digits terminal held store prior)))
  (equal (getpropc 'ts-matrix-div-the-128-clock-division-history-establishes-prefetch-running-hold-and-retirement
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pins (ts-pr-division-pins read hold issue digits terminal held store)))
 (implies (and (member-equal pc '(12 16 20 69 73)) (equal (len digits) 63) (equal (len held) 60)
      (ts-matrix-div-pin-history-p pc 0 row pins prior))
   (and (ts-fr-read-p pc (ts-matrix-div-bank pc) row read hold prior)
        (ts-fd-window-p pc issue digits terminal held store (ts-pr-fetch-state read hold prior))
        (ts-pr-division-rows-hold-p pc pins prior)))))
  (equal (getpropc 'ts-matrix-div-one-reached-division-supplies-the-entire-numerical-window-and-the-clipping-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((pins (ts-pr-division-pins read hold issue digits terminal held store)) (after (ts-row-replay pins prior)))
 (implies (and (ts-matrix-div-domain pc row ell pos limit) (equal (len digits) 63) (equal (len held) 60)
      (ts-ds-aligned-p pc 0 row ell pos limit (ts-qn-env read prior))
      (ts-clearing-clock-pins-p pins prior))
   (and (ts-fr-read-p pc (ts-matrix-div-bank pc) row read hold prior) (ts-fd-window-p pc issue digits terminal held store (ts-pr-fetch-state read hold prior))
        (ts-pr-division-rows-hold-p pc pins prior) (ts-matrix-site-p (1+ pc) row 0 ell pos limit)
        (ts-matrix-aligned-p (1+ pc) 0 row 0 ell pos limit (ts-qn-env next after)) (ts-div-safe-flags-p (ts-qn-env next after))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-matrix-division-clocks-events-match)
