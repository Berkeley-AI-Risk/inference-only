(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rs-each-rotary-clip-transfers-the-addressed-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rs-ready-p pc age env) t
      (unsigned-byte-p 64 word) (equal (ts-rs-current pc age env) (ts-rs-expected pc age word)))
   (equal (svex-eval (ts-rs-clip-output pc age t) env) (svex-eval (ts-rs-clip-output pc age nil) env))))
  (equal (getpropc 'ts-rs-the-fitted-storage-pipeline-carries-each-scalar-to-its-write
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-rs-ready-p pc age before) (unsigned-byte-p 64 word)
            (equal (ts-rs-current pc age before) (ts-rs-expected pc age word)))
    (if (equal age 7) (equal (svex-eval (ts-head-score-word-form "head_score" 40) before) (ts-rs-reference pc word))
        (equal (ts-rs-current pc (1+ age) after) (ts-rs-expected pc (1+ age) word))))))
  (equal (getpropc 'ts-rs-the-eight-clocks-present-the-saturated-original-scalar-on-the-query-or-key-write-bus
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc *ts-rs-sites*) (ts-ssm-window-p 8 pc pins prior) (unsigned-byte-p 64 (ts-rs-input pc pins prior)))
   (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) (ts-rs-reference pc (ts-rs-input pc pins prior)))))
  (equal (getpropc 'ts-rs-the-rotary-store-updates-only-its-even-or-odd-cell-on-the-eighth-edge
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rs-entry-p pc row pins prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
     (if (and (equal bank (ts-rs-bank pc)) (equal (ts-rs-cell-index pc row) probe))
          (4vec-concat 40 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) 0)
          (ts-fr-word bank probe prior)))))
  (equal (getpropc 'ts-rs-the-four-rotary-stores-write-the-original-saturated-value-and-preserve-every-other-projection-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (ts-rs-input pc pins prior)))
 (implies (and (ts-rs-entry-p pc row pins prior) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 64 word))
   (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
      (if (and (equal bank (ts-rs-bank pc)) (equal probe (ts-rs-cell-index pc row))) (ts-rs-reference pc word) (ts-fr-word bank probe prior))))))
  (equal (getpropc 'ts-rwalk-rotary-instructions-hold-the-physical-sum-operand
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-rwalk-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env))))
  (equal (getpropc 'ts-rwalk-rotary-clocks-preserve-the-registered-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)))
  (implies (and (ts-qn-bits-p p) (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-rwalk-pcs*)
            (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
   (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior)))))
  (equal (getpropc 'ts-rwalk-each-live-rotary-clock-advances-the-controller-and-preserves-its-engine-and-register-invariants
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rwalk-clock-p s) (ts-resreg-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-factor-clock-p (nth 2 s) (nth 3 s) (ts-qn-env p prior))
        (ts-resreg-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p)))))
  (equal (getpropc 'ts-rwalk-every-rotary-clock-has-the-next-reference-instruction-coordinate
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-rwalk-coordinate i ell pos limit)))
 (implies (and (ts-rwalk-domain ell pos limit) (natp i) (< i 14592))
   (and (ts-rwalk-clock-p s) (equal (ts-body-next-coordinate s) (ts-rwalk-coordinate (1+ i) ell pos limit))))))
  (equal (getpropc 'ts-rwalk-one-rotary-entry-determines-every-clock-and-both-engine-schedules-through-cache-entry
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 14592) (ts-rwalk-domain ell pos limit)
       (ts-resreg-state-p (ts-rwalk-coordinate 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-rwalk-coordinate n ell pos limit) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-rwalk-all-14592-clocks-reach-the-key-value-cache-copy
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rwalk-domain ell pos limit)
    (ts-resreg-state-p (list 1 0 22 0 0 0 0 ell pos limit) (nth 0 pins) prior)
    (ts-nc-live-window-p 14592 pins prior))
  (ts-resreg-state-p (list 1 0 38 0 0 0 0 ell pos limit) (nth 14592 pins) (ts-mp-state-at 14592 pins prior))))
  (equal (getpropc 'ts-rr-other-rotary-instructions-preserve-the-selected-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)))
 (implies (and (booleanp b) (ts-qn-bits-p p) (member-equal (svex-eval (ts-launch-observe :pc) env) (ts-rr-scalar-sites b))
               (unsigned-byte-p 64 (svex-eval (ts-rr-scalar b nil) env)))
   (equal (svex-eval (ts-rr-scalar b nil) (ts-factor-rising-env p q prior)) (svex-eval (ts-rr-scalar b nil) env)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-stores-and-flat-control-events-match)
