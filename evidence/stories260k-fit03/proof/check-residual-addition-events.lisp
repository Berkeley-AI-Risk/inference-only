(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-add-both-projection-planes-use-the-fitted-thirty-two-read-lanes
                   'acl2::untranslated-theorem nil (w state))
         '(implies (booleanp high) (equal (svex-eval (ts-add-q high t) env) (svex-eval (ts-add-plane-next high) env))))
  (equal (getpropc 'ts-addr-both-residual-adds-read-the-current-x-and-projection-row-and-hold-it
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-addr-clock-p pc age row env) (member-equal age '(0 1)) (member-equal bank '(:x nil t)))
   (and (equal (svex-eval (if (eq bank :x) (ts-x-enable) (ts-add-read-enable bank)) env) (if (equal age 0) 1 0))
        (implies (equal age 0)
          (equal (svex-eval (if (eq bank :x) (ts-x-base) (ts-add-read-base bank)) env) (* (if (eq bank :x) 16 32) row))))))
  (equal (getpropc 'ts-addr-x-read
                   'acl2::untranslated-theorem nil (w state))
         '(let ((col (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 6 col) (ts-addr-clock-p pc 0 col env))
    (equal (svex-eval (ts-x-out t) env) (4vec-part-select (* 16 col) 16 (svex-eval (ts-x-storage nil) env))))))
  (equal (getpropc 'ts-addr-x-hold
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-addr-clock-p pc 1 row env) (equal (svex-eval (ts-x-out t) env) (svex-eval (ts-x-out nil) env))))
  (equal (getpropc 'ts-addr-a-qualified-read-loads-the-addressed-projection-plane
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-addr-clock-p pc 0 row env))
  (equal (svex-eval (ts-add-q high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-add-bank high) env)))))
  (equal (getpropc 'ts-addr-a-qualified-hold-keeps-the-projection-output
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-addr-clock-p pc 1 row env))
   (equal (svex-eval (ts-add-q high t) env) (4vec-concat 32 (svex-eval (ts-add-q high nil) env) 0))))
  (equal (getpropc 'ts-addr-two-fitted-reads-load-the-original-x-and-projection-cells-for-addition
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-addr-clock-p pc 0 row read) (ts-addr-clock-p pc 1 row hold))
    (and (equal (svex-eval (ts-x-out nil) issue) (ts-x-word row prior))
         (equal (svex-eval (ts-add-out nil) issue) (ts-addr-projection-word row prior))))))
  (equal (getpropc 'ts-ap-the-two-residual-adds-produce-and-retain-the-signed-sum
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ap-live-p pc age env) (ts-ap-defined-p age env))
  (equal (svex-eval (if (equal age 7) (ts-norm-a "a_q" t) (ts-add-simple t)) env)
       (if (equal age 2) (ts-ap-add-word (svex-eval (ts-x-out nil) env) (svex-eval (ts-add-out nil) env))
                          (svex-eval (ts-add-simple nil) env)))))
  (equal (getpropc 'ts-ap-the-residual-add-instruction-writes-the-sum-of-the-original-two-ram-cells
                   'acl2::untranslated-theorem nil (w state))
         '(let ((x (ts-x-word row prior)) (y (ts-addr-projection-word row prior)))
  (implies (and (ts-ap-window-p pc row pins prior) (unsigned-byte-p 16 x) (unsigned-byte-p 40 y))
   (equal (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env next (ts-mp-state-at 8 pins prior))) (ts-ap-add-word x y)))))
  (equal (getpropc 'ts-ap-both-sixteen-clock-residuals-install-the-clipped-sum-of-the-original-cells
                   'acl2::untranslated-theorem nil (w state))
         '(let ((x (ts-x-word row prior)) (y (ts-addr-projection-word row prior)))
  (implies (and (ts-ap-row-p pc row adds clips prior) (unsigned-byte-p 6 probe)
                (unsigned-byte-p 16 x) (unsigned-byte-p 40 y))
   (equal (ts-x-word probe (ts-ap-after-row adds clips prior))
          (if (equal probe row) (loghead 16 (ts-ap-model-residual x y)) (ts-x-word probe prior))))))
  (equal (getpropc 'ts-ap-the-physical-residual-row-refines-the-original-trained-program
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((y (ts-addr-projection-word row prior)) (rom (acl2::stories260k-fixed-rom))
        (next-ram (acl2::s14-residual-run 1 row ell pos ram rom tape))
        (actual (ts-x-word probe (ts-ap-after-row adds clips prior))))
  (implies (and (ts-ap-row-p pc row adds clips prior) (unsigned-byte-p 6 probe) (ts-ref-x-ram-agrees-p prior ram tape)
                (unsigned-byte-p 40 y) (equal (logext 40 y) (acl2::tp-read (list :out row) ram rom tape)))
     (and (unsigned-byte-p 16 actual)
          (equal (logext 16 actual) (acl2::tp-read (list :x probe) next-ram rom tape))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-residual-addition-events-match)
