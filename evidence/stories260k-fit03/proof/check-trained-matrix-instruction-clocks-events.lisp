(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-matrix-the-five-projections-follow-their-original-loop-order
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-matrix-site-p pc row column ell pos limit) (unsigned-byte-p 3 age)) (ts-matrix-model-step pc age row column ell pos limit)))
  (equal (getpropc 'ts-matrix-one-uncancelled-clock-advances-the-projection-and-retains-both-engine-schedules
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (ts-matrix-site-p pc row column ell pos limit) (unsigned-byte-p 3 age) (ts-qn-bits-p p)
     (ts-matrix-aligned-p pc age row column ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p pc age env) (ts-matrix-aligned-p pc (1+ age) row column ell pos limit next)))))
  (equal (getpropc 'ts-matrix-one-entry-determines-all-eight-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 8) (ts-matrix-site-p pc row column ell pos limit) (ts-nc-live-window-p n pins prior)
               (ts-matrix-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-ssm-window-p n pc pins prior) (ts-matrix-aligned-p pc n row column ell pos limit (ts-mp-env-at n pins prior)))))
  (equal (getpropc 'ts-matrix-the-eight-clock-end-state-is-aligned-for-any-next-pin
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-matrix-site-p pc row column ell pos limit) (ts-nc-live-window-p 8 pins prior)
               (ts-matrix-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-ssm-window-p 8 pc pins prior)
        (ts-matrix-aligned-p pc 8 row column ell pos limit (ts-qn-env q (ts-mp-state-at 8 pins prior))))))
  (equal (getpropc 'ts-matrix-each-of-the-five-multiply-instructions-fetches-its-trained-coefficient-and-normalized-column
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(11 15 19 68 72)) (ts-matrix-site-p pc row column ell pos limit)
      (ts-nc-live-window-p 8 pins prior) (ts-matrix-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (ts-fu-coordinate-p pc ell row column pins prior)))
  (equal (getpropc 'ts-matrix-one-reached-instruction-supplies-all-the-gate-and-up-write-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 8) (ts-matrix-site-p pc row column ell pos limit) (ts-nc-live-window-p n pins prior)
       (ts-matrix-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (implies (member-equal pc '(68 72)) (ts-fw-slot-p n pc row pins prior))
        (implies (member-equal pc '(67 70 71 74)) (ts-fc-window-p n pc row pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-matrix-instruction-clocks-events-match)
