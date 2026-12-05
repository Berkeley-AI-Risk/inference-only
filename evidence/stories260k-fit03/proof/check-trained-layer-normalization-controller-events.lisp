(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-midclock-the-eight-layer-instructions-have-their-executable-controller-successor
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-midclock-domain base row ell pos limit) (ts-midclock-age-p phase age))
  (ts-midclock-step base phase age row ell pos limit)))
  (equal (getpropc 'ts-midclock-one-qualified-edge-advances-the-actual-controller-at-both-layer-normalizers
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-qn-env q (ts-row-state-after prior p))))
  (implies (and (ts-midclock-domain base row ell pos limit) (ts-midclock-age-p phase age)
     (equal (ts-body-state env) (ts-midclock-coordinate base phase age row ell pos limit)) (ts-qn-bits-p p)
     (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-engine-ready-p env))
    (equal (ts-body-state next) (ts-midclock-coordinate base phase (1+ age) row ell pos limit)))))
  (equal (getpropc 'ts-midclock-every-qualified-gain-scale-divide-or-clip-instruction-follows-its-full-clock-sequence
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp age) (natp stop) (member-equal phase '(0 1 2 3)) (<= stop (ts-midclock-length phase))
    (equal (+ age (len pins)) stop) (ts-midclock-domain base row ell pos limit)
    (equal (ts-body-state (ts-qn-env (car (append pins future)) prior)) (ts-midclock-coordinate base phase age row ell pos limit))
    (ts-run-contacts-p pins prior))
  (and (ts-midclock-observed-p base phase age row ell pos limit pins prior)
       (equal (ts-body-state (ts-qn-env (car future) (ts-row-replay pins prior))) (ts-midclock-coordinate base phase stop row ell pos limit)))))
  (equal (getpropc 'ts-midslot-a-qualified-clock-advances-the-whole-row-and-both-arithmetic-engines
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (next (ts-qn-env q (ts-row-state-after prior p))))
  (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
    (ts-midslot-aligned-p base i row ell pos limit env) (ts-qn-bits-p p)
    (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-engine-ready-p env))
    (ts-midslot-aligned-p base (1+ i) row ell pos limit next))))
  (equal (getpropc 'ts-midslot-the-entry-determines-the-controller-and-engines-through-every-clock-of-a-layer-normalization-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 152) (ts-midclock-domain base row ell pos limit) (ts-midslot-contacts-p n pins prior)
       (ts-midslot-aligned-p base 0 row ell pos limit (ts-mp-env-at 0 pins prior)))
   (ts-midslot-aligned-p base n row ell pos limit (ts-mp-env-at n pins prior))))
  (equal (getpropc 'ts-midslot-every-fitted-clock-reports-its-exact-row-layer-phase-and-age
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior) (ts-midslot-valid-p i))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (+ base (ts-midslot-phase i)) (ts-midslot-age i) env)
     (ts-engine-ready-p env) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env)
     (equal (svex-eval (ts-gain-row) env) row) (equal (svex-eval (ts-launch-observe :layer) env) ell)
     (equal (svex-eval (ts-launch-observe :position) env) pos)))))
  (equal (getpropc 'ts-midslot-the-row-schedule-launches-exactly-64-divider-digits-and-retires-the-quotient
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)) (pc (+ 2 base)))
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
          (natp i) (<= 18 i) (< i 144))
   (and (ts-qn-bits-p (nth i pins))
      (implies (equal i 18) (ts-middiv-clock-p pc nil env)) (implies (and (< 18 i) (<= i 82)) (ts-qn-running-p env))
      (implies (equal i 82) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63))
      (implies (and (< 82 i) (< i 143)) (ts-qn-hold-p env))
      (implies (equal i 143) (ts-middiv-clock-p pc t env))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-normalization-controller-events-match)
