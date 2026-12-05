(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-qwalk-attention-projections-hold-the-physical-sum-operand
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-qwalk-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env))))
  (equal (getpropc 'ts-qwalk-projection-clocks-preserve-the-registered-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)))
  (implies (and (ts-qn-bits-p p) (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-qwalk-pcs*)
            (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
   (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior)))))
  (equal (getpropc 'ts-qwalk-each-live-projection-clock-advances-the-controller-and-preserves-its-engine-and-register-invariants
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qwalk-clock-p s) (ts-resreg-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-factor-clock-p (nth 2 s) (nth 3 s) (ts-qn-env p prior))
        (ts-resreg-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p)))))
  (equal (getpropc 'ts-qwalk-every-projection-clock-has-the-next-reference-instruction-coordinate
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-qwalk-coordinate pc i ell pos limit)))
  (implies (and (ts-qwalk-domain pc ell pos limit) (natp i) (< i (ts-qwalk-end pc)))
    (and (ts-qwalk-clock-p s) (equal (ts-body-next-coordinate s) (ts-qwalk-coordinate pc (1+ i) ell pos limit))))))
  (equal (getpropc 'ts-qwalk-one-entry-determines-every-cursor-and-both-engine-schedules-through-the-last-projection-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n (ts-qwalk-end pc)) (ts-qwalk-domain pc ell pos limit)
       (ts-resreg-state-p (ts-qwalk-coordinate pc 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-qwalk-coordinate pc n ell pos limit) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-qwalk-the-83968-clock-history-from-query-initialization-to-rotary-entry
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qwalk-domain 12 ell pos limit)
       (ts-resreg-state-p (ts-qwalk-coordinate 12 0 ell pos limit) (nth 0 pins) prior)
       (ts-nc-live-window-p 83968 pins prior))
   (and (ts-resreg-state-p (ts-qwalk-coordinate 16 0 ell pos limit) (nth 41984 pins) (ts-mp-state-at 41984 pins prior))
        (ts-resreg-state-p (ts-qwalk-coordinate 20 0 ell pos limit) (nth 62976 pins) (ts-mp-state-at 62976 pins prior))
        (ts-resreg-state-p (list 1 0 22 0 0 0 0 ell pos limit) (nth 83968 pins) (ts-mp-state-at 83968 pins prior)))))
  (equal (getpropc 'ts-qwalk-the-single-pin-history-determines-every-clock-of-all-three-projections
                   'acl2::untranslated-theorem nil (w state))
         '(let ((i (+ (ts-qwalk-offset pc) n)))
 (implies (and (member-equal pc *ts-qv-dividers*) (natp n) (<= n (ts-qwalk-end pc))
       (ts-qwalk-domain 12 ell pos limit)
       (ts-resreg-state-p (ts-qwalk-coordinate 12 0 ell pos limit) (nth 0 pins) prior)
       (ts-nc-live-window-p 83968 pins prior))
    (ts-resreg-state-p (ts-qwalk-coordinate pc n ell pos limit) (nth i pins) (ts-mp-state-at i pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-query-key-value-flat-control-events-match)
