(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ds-both-fixed-divisors-use-the-reference-128-clock-instruction
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ds-domain pc row ell pos limit) (unsigned-byte-p 7 age)) (ts-ds-model-step pc age row ell pos limit)))
  (equal (getpropc 'ts-ds-one-live-clock-advances-the-division-and-preserves-its-fault-and-engine-invariants
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
 (implies (and (ts-ds-domain pc row ell pos limit) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
       (ts-ds-aligned-p pc age row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
    (and (ts-engine-ready-p env) (ts-factor-clock-p pc age env) (ts-ds-aligned-p pc (1+ age) row ell pos limit next)))))
  (equal (getpropc 'ts-ds-one-division-entry-determines-the-entire-clock-history
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp age) (natp stop) (<= stop 128) (equal (+ age (len pins)) stop)
       (ts-ds-domain pc row ell pos limit) (ts-clearing-clock-pins-p pins prior)
       (ts-ds-aligned-p pc age row ell pos limit (ts-qn-env (car (append pins future)) prior)))
    (and (ts-ds-pin-history-p pc age row pins prior)
         (ts-ds-aligned-p pc stop row ell pos limit (ts-qn-env (car future) (ts-row-replay pins prior))))))
  (equal (getpropc 'ts-ds-the-128-clock-division-history-establishes-prefetch-running-hold-and-retirement
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pins (ts-pr-division-pins read hold issue digits terminal held store)))
 (implies (and (member-equal pc '(55 86)) (equal (len digits) 63) (equal (len held) 60)
      (ts-ds-aux-at-issue pc issue read hold prior) (ts-ds-pin-history-p pc 0 row pins prior))
   (and (ts-pr-prefetch-p pc row read hold prior)
        (ts-pd-window-p pc issue digits terminal held store (ts-pr-fetch-state read hold prior))
        (ts-pr-division-rows-hold-p pc pins prior)))))
  (equal (getpropc 'ts-ds-one-reached-division-supplies-the-entire-numerical-window-and-the-clipping-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((pins (ts-pr-division-pins read hold issue digits terminal held store)) (after (ts-row-replay pins prior)))
 (implies (and (ts-ds-domain pc row ell pos limit) (equal (len digits) 63) (equal (len held) 60)
      (ts-ds-aligned-p pc 0 row ell pos limit (ts-qn-env read prior))
      (ts-clearing-clock-pins-p pins prior) (ts-ds-aux-at-issue pc issue read hold prior))
   (and (ts-pr-prefetch-p pc row read hold prior) (ts-pd-window-p pc issue digits terminal held store (ts-pr-fetch-state read hold prior))
        (ts-pr-division-rows-hold-p pc pins prior) (ts-mc-site-p (1+ pc) row 0 ell pos limit)
        (ts-mc-aligned-p (1+ pc) 0 row 0 ell pos limit (ts-qn-env next after)) (ts-div-safe-flags-p (ts-qn-env next after))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-divider-schedule-events-match)
