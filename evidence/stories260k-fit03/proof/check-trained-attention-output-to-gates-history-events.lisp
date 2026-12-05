(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tailgate-the-two-projections-and-all-172-activations-deliver-the-trained-output-projection-inputs
                   'acl2::untranslated-theorem nil (w state))
         '(let ((input (ts-fj-layer-state 32 ell pos ram tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 258688 pins prior)
       (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
       (ts-ff-frame-aux-p prior) (ts-dual-lut-ready-p prior)
       (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape))
    (ts-tailgate-output-p ell pos limit q (ts-mp-state-at 258688 pins prior) ram tape))))
  (equal (getpropc 'ts-tailgate-the-feedforward-normalization-and-activation-supply-the-trained-gates-in-269072-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-midrms-domain 59 ell pos limit) (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 pins) prior)
       (ts-nc-live-window-p 269072 pins prior) (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 28 ell pos ram tape) tape)
       (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
    (ts-tailgate-output-p ell pos limit q (ts-mp-state-at 269072 pins prior) ram tape)))
  (equal (getpropc 'ts-tailgate-the-attention-residual-and-feedforward-block-deliver-the-trained-gates-in-270096-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 270096 pins prior)
     (ts-resreg-state-p (ts-resrow-coordinate 57 0 ell pos limit) (nth 0 pins) prior)
     (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 27 ell pos ram tape) tape)
     (ts-pv-output-agrees-p prior (ts-fj-layer-state 27 ell pos ram tape) tape))
   (ts-tailgate-output-p ell pos limit q (ts-mp-state-at 270096 pins prior) ram tape)))
  (equal (getpropc 'ts-tailgate-the-312080-clocks-from-any-trained-attention-output-deliver-the-trained-feedforward-gates
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 312080 pins prior)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior)
      (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape))
    (ts-tailgate-output-p ell pos limit q (ts-mp-state-at 312080 pins prior) ram tape))))
  (equal (getpropc 'ts-tailgate-the-690146-clock-trained-token-follows-from-the-fifth-attention-output-with-no-later-datapath-assumptions
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)) (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))) (cross (ts-mp-env-at 690145 raw start))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
     (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-output-to-gates-history-events-match)
