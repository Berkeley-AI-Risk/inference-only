(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ssm-accumulation-adds-the-issued-activation-square
                   'acl2::untranslated-theorem nil (w state))
         '(let ((ss (ts-ssm-entry-ss pins prior)) (x (ts-ssm-activation pins prior)))
  (implies (and (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p 8 pc pins prior)
     (unsigned-byte-p 37 ss) (unsigned-byte-p 16 x))
    (equal (ts-ssm-at 8 (ts-rms-ss nil nil))
           (+ ss (* (logext 16 x) (logext 16 x)))))))
  (equal (getpropc 'ts-ssm-scaling-writes-the-exact-root-radicand
                   'acl2::untranslated-theorem nil (w state))
         '(let ((ss (ts-ssm-entry-ss pins prior)))
  (implies (and (member-equal pc (ts-rms-sites t)) (ts-ssm-window-p 8 pc pins prior)
     (unsigned-byte-p 37 ss))
    (equal (ts-ssm-at 8 (ts-mp-den t nil))
           (+ 10737 (* ss 256))))))
  (equal (getpropc 'ts-ssx-the-squared-activation-is-the-addressed-cell-of-entry-ram
                   'acl2::untranslated-theorem nil (w state))
         '(let ((row (svex-eval (ts-gain-row) (ts-mp-env-at 0 pins prior))))
  (implies (and (ts-ssm-window-p 8 pc pins prior) (member-equal pc (ts-rms-sites nil)) (unsigned-byte-p 6 row))
      (equal (ts-ssm-activation pins prior) (ts-x-word row prior)))))
  (equal (getpropc 'ts-ssx-an-eight-clock-accumulation-adds-the-square-of-the-addressed-activation
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((row (svex-eval (ts-gain-row) (ts-mp-env-at 0 pins prior)))
        (word (ts-x-word row prior)) (v (logext 16 word)) (ss (ts-ssm-entry-ss pins prior)))
  (implies (and (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p 8 pc pins prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 16 word) (unsigned-byte-p 37 ss))
    (equal (svex-eval (ts-rms-ss nil nil) (ts-mp-env-at 8 pins prior)) (+ ss (* v v))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-rms-accumulation-events-match)
