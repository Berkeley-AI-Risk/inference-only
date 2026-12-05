(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-midlive-the-normalization-rows-preserve-the-sum-operand-latch
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-midlive-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env))))
  (equal (getpropc 'ts-midlive-the-two-engine-invariants-and-safe-flags-imply-every-ready-contact-in-a-normalization-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
          (ts-midslot-aligned-p base i row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0)
          (ts-div-safe-flags-p env))
   (and (ts-engine-ready-p env) (ts-slow-input-ready-p nil env)
        (ts-factor-clock-p (+ base (ts-midslot-phase i)) (ts-midslot-age i) env)
        (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-midlive-pcs*)
        (< (svex-eval (ts-launch-observe :pc) env) 99))))
  (equal (getpropc 'ts-midlive-one-uncancelled-normalization-clock-preserves-the-flags-and-defined-sum-and-advances-both-engines
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (after (ts-row-state-after prior p)))
  (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
     (ts-midslot-aligned-p base i row ell pos limit env) (ts-ff-frame-aux-p prior) (ts-qn-bits-p p)
     (equal (svex-eval (ts-control-cancel-form) env) 0) (implies (equal i 18) (ts-midlive-positive-den-p env)))
    (and (ts-engine-ready-p env) (ts-ff-frame-aux-p after) (ts-midslot-aligned-p base (1+ i) row ell pos limit (ts-qn-env q after))))))
  (equal (getpropc 'ts-midlive-uncancelled-pins-and-the-original-positive-divisor-determine-the-entire-row-schedule
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 152) (ts-midlive-entry-p base row ell pos limit pins prior) (ts-nc-live-window-p n pins prior))
   (ts-midlive-prefix n base row ell pos limit pins prior)))
  (equal (getpropc 'ts-midlive-the-live-row-establishes-all-the-controls-and-retains-the-next-entry-registers
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-midlive-entry-p base row ell pos limit pins prior) (ts-nc-live-window-p 152 pins prior))
  (and (ts-midkeep-row-clocks-p (ts-midflat-record pins) base ell row prior)
       (ts-ff-frame-aux-p (ts-mp-state-at 152 pins prior))
       (ts-midslot-aligned-p base 152 row ell pos limit (ts-mp-env-at 152 pins prior)))))
  (equal (getpropc 'ts-midlive-a-single-live-row-starting-on-its-original-inputs-writes-the-trained-value-without-assuming-engine-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-mp-state-at 152 pins prior)))
 (implies (and (ts-midlive-entry-p base row ell pos limit pins prior) (ts-nc-live-window-p 152 pins prior)
      (ts-midkeep-inputs-p ram tape prior) (unsigned-byte-p 6 probe))
   (and (equal (ts-head-activation-column-word probe after)
          (if (equal probe row) (loghead 16 (ts-midframe-program-value base ell pos row ram tape)) (ts-head-activation-column-word probe prior)))
        (ts-midkeep-inputs-p ram tape after)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-normalization-live-row-events-match)
