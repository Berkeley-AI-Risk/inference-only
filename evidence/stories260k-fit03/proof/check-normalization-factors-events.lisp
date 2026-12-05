(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-mp-the-physical-divide-issues-the-gain-weighted-activation-times-512
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-mp-prefix-p 18 pins prior) (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)))
    (equal (ts-mp-at 18 (ts-div-source :a)) (loghead 64 (* (ts-mp-gained-value pins prior) 512)))))
  (equal (getpropc 'ts-mp-the-reached-normalization-row-establishes-its-first-eighteen-clock-conditions
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 18) (<= n (len pins)) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
               (ts-run-contacts-p pins prior) (ts-nw-aligned-p 0 row pos (car pins) prior))
    (and (ts-mp-prefix-p n pins prior) (ts-run-contacts-p (nthcdr n pins) (ts-mp-state-at n pins prior))
         (ts-nw-aligned-p n row pos (nth n pins) (ts-mp-state-at n pins prior)))))
  (equal (getpropc 'ts-mp-the-divide-operands-from-the-single-reached-row-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pins (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
               (ts-nw-aligned-p 0 row pos (car pins) prior) (ts-run-contacts-p pins prior)
               (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)) (unsigned-byte-p 48 (ts-mp-denominator parts prior)))
      (and (equal (ts-nw-numerator parts prior) (loghead 64 (ts-mp-scaled-activation parts prior)))
           (equal (logext 64 (ts-nw-numerator parts prior)) (ts-mp-scaled-activation parts prior))
           (equal (ts-nw-denominator parts prior) (ts-mp-denominator parts prior))))))
  (equal (getpropc 'ts-mp-one-complete-row-stores-the-scaled-gain-product-divided-by-its-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(let ((prep (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (equal (len clip) 8) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
        (ts-nw-aligned-p 0 row pos (car prep) prior) (ts-run-contacts-p prep prior) (ts-run-contacts-p clip (ts-row-replay prep prior))
        (ts-factor-data-p 94 (ts-mp-env-at 2 prep prior)) (unsigned-byte-p 47 (ts-mp-denominator parts prior)) (posp (ts-mp-denominator parts prior)))
   (equal (ts-head-activation-column-word probe (ts-frame-next-row clip prep prior))
          (if (equal probe row) (ts-mp-reference-activation parts prior) (ts-head-activation-column-word probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-normalization-factors-events-match)
