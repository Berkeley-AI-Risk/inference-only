(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-resreg-both-output-projections-and-residuals-preserve-the-physical-sum-operand
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-resreg-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env))))
  (equal (getpropc 'ts-resreg-a-projection-or-residual-clock-retains-the-registered-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)))
  (implies (and (ts-qn-bits-p p) (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-resreg-pcs*)
            (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
   (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior)))))
  (equal (getpropc 'ts-resreg-an-ordinary-live-output-clock-advances-the-cursor-and-preserves-both-engines-faults-lookup-and-sum
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-resreg-ordinary-p s) (ts-resreg-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-factor-clock-p (nth 2 s) (nth 3 s) (ts-qn-env p prior))
        (ts-resreg-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p)))))
  (equal (getpropc 'ts-resrow-the-ordinary-clock-at-every-residual-age-has-the-next-trained-controller-coordinate
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-resrow-coordinate pc i ell pos limit)))
  (implies (and (unsigned-byte-p 10 i) (ts-resrow-domain pc ell pos limit))
     (and (ts-resreg-ordinary-p s) (equal (ts-body-next-coordinate s) (ts-resrow-coordinate pc (1+ i) ell pos limit))))))
  (equal (getpropc 'ts-resrow-one-residual-entry-determines-all-1024-physical-cursors-and-live-registers
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 1024) (ts-resrow-domain pc ell pos limit)
     (ts-resreg-state-p (ts-resrow-coordinate pc 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-resrow-coordinate pc n ell pos limit) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-range-length
                   'acl2::untranslated-theorem nil (w state))
         '(implies (natp n) (equal (len (ts-fb-ticks n k pins)) n)))
  (equal (getpropc 'ts-range-tick-state
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp k) (natp n) (natp i) (<= i n))
  (equal (ts-mp-state-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k i) pins prior))))
  (equal (getpropc 'ts-range-tick-env
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp k) (natp n) (natp i) (< i n))
  (equal (ts-mp-env-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-env-at (+ k i) pins prior))))
  (equal (getpropc 'ts-range-prefix-live
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp k) (natp n) (natp i) (<= i n) (ts-nc-live-window-p (+ k n) pins prior))
   (ts-nc-live-window-p i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior))))
  (equal (getpropc 'ts-resrow-the-paired-add-and-store-records-use-the-original-1024-pin-samples
                   'acl2::untranslated-theorem nil (w state))
         '(let ((rec (ts-resrow-records n k pins)) (start (ts-mp-state-at k pins prior)))
  (implies (and (ts-resrow-run-p pc ell pos limit pins prior) (natp n) (natp k) (<= (+ k (* 16 n)) 1024))
    (and (ts-pc-live-rows n pc rec start) (equal (ts-pv-after n rec start) (ts-mp-state-at (+ k (* 16 n)) pins prior))))))
  (equal (getpropc 'ts-resrow-the-1024-fitted-residual-clocks-compute-the-real-program-cut-for-every-layer-and-position
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-resrow-before pc ell pos ram tape)) (out (ts-resrow-after pc ell pos ram tape)) (after (ts-mp-state-at 1024 pins prior)))
  (implies (and (ts-resrow-run-p pc ell pos limit pins prior) (ts-ref-x-ram-agrees-p prior before tape) (ts-pv-output-agrees-p prior before tape))
    (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)
         (ts-resreg-state-p (ts-pc-coordinate (1+ pc) 8 63 ell pos limit) (nth 1024 pins) after)))))
  (equal (getpropc 'ts-resrow-the-attention-residual-supplies-the-trained-inputs-and-registers-of-the-feedforward-normalizer
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-mp-state-at 1024 pins prior)) (tail (nthcdr 1024 pins)) (before (ts-fj-layer-state 27 ell pos ram tape)))
  (implies (and (ts-resrow-run-p 57 ell pos limit pins prior) (ts-ref-x-ram-agrees-p prior before tape) (ts-pv-output-agrees-p prior before tape))
    (and (ts-ref-x-ram-agrees-p after (ts-fj-layer-state 28 ell pos ram tape) tape)
        (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 tail) after) (unsigned-byte-p 48 (ts-ff-frame-sum after))))))
  (equal (getpropc 'ts-resrow-from-the-fifth-attention-residual-to-the-trained-temperature-one-commit
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((entry (ts-mp-state-at 1024 history origin)) (all-pins (nthcdr 1024 history))
        (prior (ts-mp-state-at 10384 all-pins entry)) (pins (nthcdr 10384 all-pins))
        (rom (acl2::stories260k-fixed-rom))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos)
     (ts-ref-x-ram-agrees-p origin (ts-fj-layer-state 27 4 pos ram tape) tape)
     (ts-pv-output-agrees-p origin (ts-fj-layer-state 27 4 pos ram tape) tape)
     (ts-resreg-state-p (ts-resrow-coordinate 57 0 4 pos pos) (nth 0 history) origin)
     (ts-nc-live-window-p 270096 history origin)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-residual-flat-history-events-match)
