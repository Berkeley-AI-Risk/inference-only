(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ri-all-instruction-boundaries-are-the-original-rotary-time-slices
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rwalk-legal pc 0 row ell pos limit) (natp i) (<= i (ts-ri-length pc))) (ts-ri-layout pc i row ell pos limit)))
  (equal (getpropc 'ts-ri-every-rotary-instruction-entry-determines-the-registers-through-its-last-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp n) (<= n (ts-ri-length pc)))
    (ts-resreg-state-p (ts-ri-coordinate pc n row ell pos limit) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-ri-the-original-entry-fixes-the-instruction-age-pair-and-position-on-every-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (natp i) (< i (ts-ri-length pc)))
     (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i env) (equal (svex-eval (ts-gain-row) env) row)
      (equal (svex-eval (ts-launch-observe :position) env) pos) (ts-iter-agrees-p nil env) (ts-div-safe-flags-p env)))))
  (equal (getpropc 'ts-ri-a-single-instruction-entry-determines-the-original-rotary-multiply-add-or-subtract
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((op (ts-ri-acc-op pc)) (a (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior)))
        (result (ts-ri-accumulate op a (ts-ri-product pc row pos prior ram tape))))
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rtr-sites*)
        (unsigned-byte-p 40 (ts-fr-word (ts-rq-bank pc) (ts-rq-index pc row) prior))
        (or (eq op :mul) (unsigned-byte-p 64 a)))
    (equal (svex-eval (ts-norm-a (ts-rc-dest op) nil) (ts-mp-env-at 8 pins prior)) result))))
  (equal (getpropc 'ts-ri-a-single-saturation-entry-updates-only-the-selected-rotary-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let ((x (ts-rs-input pc pins prior)))
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rs-sites*)
               (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 64 x))
   (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
          (if (and (eq bank (ts-rs-bank pc)) (equal probe (ts-rs-cell-index pc row)))
              (ts-rs-reference pc x) (ts-fr-word bank probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-instruction-history-events-match)
