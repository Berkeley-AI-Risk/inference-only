(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-x-a-qualified-bank-read-loads-the-actual-addressed-activation
                   'acl2::untranslated-theorem nil (w state))
         '(let ((col (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 6 col) (equal (svex-eval (ts-gain-enabled 0) env) 1))
    (equal (svex-eval (ts-x-out t) env) (4vec-part-select (* 16 col) 16 (svex-eval (ts-x-storage nil) env))))))
  (equal (getpropc 'ts-x-two-physical-clocks-deliver-the-addressed-ram-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q)
       (unsigned-byte-p 6 (svex-eval (ts-gain-row) read))
       (equal (svex-eval (ts-gain-enabled 0) read) 1)
       (equal (svex-eval (ts-gain-enabled 1) hold) 1))
     (equal (svex-eval (ts-factor-x) issue) (ts-x-word (svex-eval (ts-gain-row) read) prior)))))
  (equal (getpropc 'ts-x-the-normalization-multiplier-issues-the-entry-states-addressed-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pins (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (ts-run-contacts-p pins prior)
                (ts-nw-aligned-p 0 row pos (car pins) prior) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos))
    (equal (svex-eval (ts-factor-x) (ts-mp-env-at 2 pins prior)) (ts-x-word row prior)))))
  (equal (getpropc 'ts-x-final-normalization-uses-the-addressed-activation-and-the-trained-gain
                   'acl2::untranslated-theorem nil (w state))
         '(let ((prep (ts-nw-prep parts)) (denominator (ts-mp-denominator parts prior)))
  (implies (and (ts-nw-layout-p parts) (equal (len clip) 8)
        (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
        (ts-nw-aligned-p 0 row pos (car prep) prior)
        (ts-run-contacts-p prep prior) (ts-run-contacts-p clip (ts-row-replay prep prior))
        (unsigned-byte-p 16 (ts-x-word row prior)) (posp denominator) (unsigned-byte-p 47 denominator))
   (equal (ts-head-activation-column-word probe (ts-frame-next-row clip prep prior))
          (if (equal probe row) (ts-x-normalized-word row prior denominator)
            (ts-head-activation-column-word probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-normalization-input-events-match)
