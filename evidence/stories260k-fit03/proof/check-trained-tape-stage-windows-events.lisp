(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tape-all-vocabulary-mac-edges-keep-the-tape
                   'acl2::untranslated-theorem nil (w state))
         '(let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
  (implies (and (natp n) (<= n 262144) (<= n (len pins)) (ts-head-clock-live-mac-p first)
       (equal (ts-head-clock-position first) 0) (ts-head-clock-uncanceled-window-p pins prior 0)
       (equal (svex-eval (ts-control-phase-form) first) 0))
   (ts-tape-active-window-p n pins prior))))
  (equal (getpropc 'ts-tape-all-mass-scan-edges-keep-the-tape
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 2048) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior)))
   (ts-tape-active-window-p n pins prior)))
  (equal (getpropc 'ts-tape-each-of-the-two-draw-edges-keeps-the-tape
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior))
        (second (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx)))))
 (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
      (ts-control-live-phase-p 5 t env) (equal (svex-eval (ts-control-cancel-form) second) 0)
      (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) env))
      (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) env)))
   (ts-tape-active-history-p (list (list rst rx) (list rotate-rst rotate-rx)) prior))))
  (equal (getpropc 'ts-tape-the-scaled-draw-product-clocks-keep-the-tape
                   'acl2::untranslated-theorem nil (w state))
         '(let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
 (implies (and (equal (+ k (len history)) 64) (ts-product-clock-ready-p k total word work first)
               (ts-head-clock-uncanceled-window-p history prior pos))
    (ts-tape-active-history-p history prior))))
  (equal (getpropc 'ts-tape-the-whole-qualified-program-prefix-keeps-the-tape
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin pins q) prior)) 0))
   (ts-tape-active-history-p pins prior)))
  (equal (getpropc 'ts-tape-active-history-composes-over-adjacent-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-tape-active-history-p (append a b) prior)
    (and (ts-tape-active-history-p a prior) (ts-tape-active-history-p b (ts-row-replay a prior)))))
  (equal (getpropc 'ts-tape-indexed-and-list-active-histories-agree
                   'acl2::untranslated-theorem nil (w state))
         '(implies (natp n)
  (equal (ts-tape-active-history-p (ts-fb-ticks n 0 pins) prior) (ts-tape-active-window-p n pins prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-tape-stage-windows-events-match)
