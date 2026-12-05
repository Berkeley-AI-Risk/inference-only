(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-issue-ordinary-pre-scoring-clocks-need-no-numerical-source-hypotheses
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((s (ts-body-state env)) (pc (nth 2 s)) (age (nth 3 s)))
  (implies (and (ts-body-canonical-active-p s) (< pc 99)
       (not (and (equal age 1) (member-equal pc '(48 76))))
       (not (and (equal age 2) (member-equal pc '(8 52 65 82 96)))))
   (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env)))))
  (equal (getpropc 'ts-issue-the-fitted-rms-gain-reads-its-source-operands-from-a-reached-root
                   'acl2::untranslated-theorem nil (w state))
         '(let ((base-index (+ 656 (* 152 n))))
  (implies (and (ts-midrms-domain pc ell pos limit)
       (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
       (ts-ref-x-ram-agrees-p prior ram tape) (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at 656 pins prior)))
       (or (equal pc 2) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior))))
       (natp n) (< n 64) (natp i) (< i 152) (ts-nc-live-window-p (+ base-index (1+ i)) pins prior))
    (and (ts-div-source-ready-p (ts-mp-env-at (+ base-index i) pins prior))
         (ts-exp-source-ready-p (ts-mp-env-at (+ base-index i) pins prior))))))
  (equal (getpropc 'ts-issue-the-final-physical-gain-reads-its-source-operands-from-a-reached-root
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (natp i) (< i 9728) (ts-nc-live-window-p (+ 657 i) pins prior)
      (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior)
      (ts-ref-x-ram-agrees-p prior ram tape))
  (and (ts-div-source-ready-p (ts-mp-env-at (+ 656 i) pins prior))
       (ts-exp-source-ready-p (ts-mp-env-at (+ 656 i) pins prior)))))
  (equal (getpropc 'ts-issue-the-reached-swiglu-prefix-supplies-its-exponential-and-divider-operands
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (natp i) (< i 192)
        (ts-nc-live-window-p (1+ i) pins prior))
   (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env)))))
  (equal (getpropc 'ts-issue-the-reached-attention-divider-prefix-supplies-the-positive-head-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
         (natp i) (< i 128) (ts-nc-live-window-p (1+ i) pins prior))
   (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env)))))
  (equal (getpropc 'ts-issue-the-reached-attention-exponential-prefix-supplies-its-source-words
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-issue-elu-entry-p head col ell pos limit pins prior)
        (unsigned-byte-p 3 i) (ts-nc-live-window-p (1+ i) pins prior))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-local-arithmetic-source-contacts-events-match)
