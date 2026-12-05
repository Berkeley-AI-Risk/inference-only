(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kfinal-a-terminal-program-step-keeps-the-position-and-stays-away-from-cache-copy
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-body-canonical-active-p s) (<= 90 (nth 2 s)) (< (nth 2 s) 99)
               (equal (nth 8 s) (nth 9 s)))
  (and (<= 90 (nth 2 (ts-body-next-coordinate s)))
       (<= (nth 2 (ts-body-next-coordinate s)) 99)
       (equal (nth 8 (ts-body-next-coordinate s)) (nth 8 s))
       (equal (nth 9 (ts-body-next-coordinate s)) (nth 9 s)))))
  (equal (getpropc 'ts-kfinal-final-normalization-and-head-clearing-retain-the-cache
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s) (<= 90 (nth 2 s))
               (equal (nth 8 s) (nth 9 s)) (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-row-replay pins prior))
          (ts-kbus-original v head col inner ell prior))))
  (equal (getpropc 'ts-kfinal-all-vocabulary-scoring-clocks-retain-every-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
 (implies (and (natp n) (<= n 262144) (<= n (len pins)) (ts-head-clock-live-mac-p first)
      (equal (ts-head-clock-position first) 0) (ts-head-clock-uncanceled-window-p pins prior 0) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state n pins prior))
          (ts-kbus-original v head col inner ell prior)))))
  (equal (getpropc 'ts-kfinal-a-passive-sampler-prefix-retains-every-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
          (ts-kfinal-passive-sampler-prefix-p n pins prior) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state n pins prior))
          (ts-kbus-original v head col inner ell prior))))
  (equal (getpropc 'ts-kfinal-all-mass-scan-clocks-retain-every-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 2048) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
     (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior)) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state n pins prior))
          (ts-kbus-original v head col inner ell prior))))
  (equal (getpropc 'ts-kfinal-all-cdf-read-and-crossing-clocks-retain-every-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 1024) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
     (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state n pins prior))
          (ts-kbus-original v head col inner ell prior))))
  (equal (getpropc 'ts-kfinal-the-two-draw-clocks-retain-every-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior))
        (second (ts-row-state-after prior (list rst rx)))
        (out (ts-row-state-after second (list rotate-rst rotate-rx))))
 (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx) (booleanp v)
        (ts-control-live-phase-p 5 t env)
        (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) env))
        (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) env)))
  (equal (ts-kbus-original v head col inner ell out) (ts-kbus-original v head col inner ell prior)))))
  (equal (getpropc 'ts-kfinal-all-scaled-draw-product-clocks-retain-every-cache-word
                   'acl2::untranslated-theorem nil (w state))
         '(let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
 (implies (and (equal (+ k (len history)) 64) (ts-product-clock-ready-p k total word work first)
               (ts-head-clock-uncanceled-window-p history prior pos) (booleanp v))
    (equal (ts-kbus-original v head col inner ell (ts-row-replay history prior))
           (ts-kbus-original v head col inner ell prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-terminal-and-sampler-cache-retention-events-match)
