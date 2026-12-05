(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-mc-the-two-projections-follow-their-original-loop-order
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-mc-site-p pc row column ell pos limit) (unsigned-byte-p 3 age)) (ts-mc-model-step pc age row column ell pos limit)))
  (equal (getpropc 'ts-mc-one-uncancelled-clock-advances-the-projection-and-retains-both-engine-schedules
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (ts-mc-site-p pc row column ell pos limit) (unsigned-byte-p 3 age) (ts-qn-bits-p p)
     (ts-mc-aligned-p pc age row column ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p pc age env) (ts-mc-aligned-p pc (1+ age) row column ell pos limit next)))))
  (equal (getpropc 'ts-mc-one-entry-determines-all-eight-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 8) (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p n pins prior)
               (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-ssm-window-p n pc pins prior) (ts-mc-aligned-p pc n row column ell pos limit (ts-mp-env-at n pins prior)))))
  (equal (getpropc 'ts-mc-the-eight-clock-end-state-is-aligned-for-any-next-pin
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p 8 pins prior)
               (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-ssm-window-p 8 pc pins prior)
        (ts-mc-aligned-p pc 8 row column ell pos limit (ts-qn-env q (ts-mp-state-at 8 pins prior))))))
  (equal (getpropc 'ts-mc-one-reached-projection-instruction-determines-all-addressed-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 8) (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p n pins prior)
       (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (ts-wd-window-p n pc row pins prior)))
  (equal (getpropc 'ts-mc-entry-to-either-multiply-add-establishes-every-required-read-coordinate
                   'acl2::untranslated-theorem nil (w state))
         '(let ((mac (ts-wd-mac pc)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p mac row column ell pos limit)
               (ts-nc-live-window-p 8 pins prior) (ts-mc-aligned-p mac 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
    (ts-pair-coordinates-p pc ell row column pins prior))))
  (equal (getpropc 'ts-mc-entry-to-clear-or-clip-establishes-the-full-write-window
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 8) (ts-ps-site-p pc) (ts-mc-site-p pc row column ell pos limit)
     (ts-nc-live-window-p n pins prior) (ts-mc-short-defined-p pc pins prior)
     (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (ts-ps-window-p n pc row pins prior)))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-instruction-schedule-events-match)
