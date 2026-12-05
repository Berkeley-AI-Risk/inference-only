(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-outwalk-each-live-output-clock-advances-the-controller-and-preserves-both-engines-faults-lookup-and-sum
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-outwalk-clock-p s) (ts-resreg-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-factor-clock-p (nth 2 s) (nth 3 s) (ts-qn-env p prior))
        (ts-resreg-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p)))))
  (equal (getpropc 'ts-outwalk-every-output-projection-clock-has-the-next-reference-instruction-coordinate
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-outwalk-coordinate pc i ell pos limit)))
  (implies (and (ts-ds-domain pc 0 ell pos limit) (natp i) (< i (ts-outwalk-end pc)))
    (and (ts-outwalk-clock-p s) (equal (ts-body-next-coordinate s) (ts-outwalk-coordinate pc (1+ i) ell pos limit))))))
  (equal (getpropc 'ts-outwalk-one-projection-entry-determines-every-fitted-cursor-and-live-register-until-the-residual
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n (ts-outwalk-end pc)) (ts-ds-domain pc 0 ell pos limit)
       (ts-resreg-state-p (ts-outwalk-coordinate pc 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-outwalk-coordinate pc n ell pos limit) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-outwalk-both-projections-deliver-the-registers-of-the-corresponding-residual-on-the-original-history
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-outwalk-end pc)) (after (ts-mp-state-at end pins prior)) (tail (nthcdr end pins)))
  (implies (and (ts-ds-domain pc 0 ell pos limit)
       (ts-resreg-state-p (ts-outwalk-coordinate pc 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p end pins prior))
    (ts-resreg-state-p (ts-resrow-coordinate (+ 2 pc) 0 ell pos limit) (nth 0 tail) after))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-output-projection-flat-control-events-match)
