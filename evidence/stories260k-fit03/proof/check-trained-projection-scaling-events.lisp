(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-pr-all-six-consumers-read-the-current-projection-row-and-hold-it
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-pr-clock-p pc age row env) (member-equal age '(0 1)) (booleanp bank))
   (and (equal (svex-eval (ts-add-read-enable bank) env) (if (equal age 0) 1 0))
        (implies (equal age 0)
          (equal (svex-eval (ts-add-read-base bank) env) (* 32 row))))))
  (equal (getpropc 'ts-pr-a-qualified-read-loads-the-addressed-projection-plane
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-pr-clock-p pc 0 row env))
  (equal (svex-eval (ts-add-q high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-add-bank high) env)))))
  (equal (getpropc 'ts-pr-a-qualified-hold-keeps-the-projection-output
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (booleanp high) (ts-pr-clock-p pc 1 row env))
   (equal (svex-eval (ts-add-q high t) env) (4vec-concat 32 (svex-eval (ts-add-q high nil) env) 0))))
  (equal (getpropc 'ts-pr-every-projection-reader-receives-the-original-addressed-forty-bit-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-pr-clock-p pc 0 row read) (ts-pr-clock-p pc 1 row hold))
    (equal (svex-eval (ts-add-out nil) issue) (ts-addr-projection-word row prior)))))
  (equal (getpropc 'ts-pr-the-136-clock-projection-row-scales-its-own-input-and-preserves-all-other-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((raw (ts-addr-projection-word row prior)) (after (ts-pr-finish-row read hold issue digits terminal held store clips prior))
        (result (ts-pr-reference-result raw)))
  (implies (and (ts-pr-scale-row-p pc row read hold issue digits terminal held store clips prior)
       (unsigned-byte-p 40 raw) (unsigned-byte-p 6 probe))
    (and (equal (ts-addr-projection-word probe after) (if (equal row probe) (loghead 40 result) (ts-addr-projection-word probe prior)))
         (implies (equal row probe) (equal (logext 40 (ts-addr-projection-word probe after)) result))))))
  (equal (getpropc 'ts-pr-the-two-executable-projections-scale-their-trained-dots
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((out (ts-pr-program-output pc ell pos ram tape)) (dot (ts-pr-dot pc ell probe ram tape))
        (expected (acl2::tp-read (list :out probe) out (acl2::stories260k-fixed-rom) tape)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 probe))
    (and (equal expected (acl2::s14-saturated-ratio dot 512)) (signed-byte-p 16 expected) (signed-byte-p 40 dot)))))
  (equal (getpropc 'ts-pr-a-reached-projection-row-advances-the-complete-trained-vector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 row)
       (ts-pr-record-p pc row rec prior) (ts-pr-agrees-p row pc ell pos ram tape prior))
  (ts-pr-agrees-p (1+ row) pc ell pos ram tape (ts-pr-run-record rec prior))))
  (equal (getpropc 'ts-pr-all-visited-rows-are-model-outputs-and-the-unvisited-rows-still-hold-their-original-dots
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (natp row) (ts-pr-program-input-p pc ell ram tape) (ts-pr-complete-p n row pc records prior)
             (ts-pr-agrees-p row pc ell pos ram tape prior))
      (ts-pr-agrees-p (+ row n) pc ell pos ram tape (ts-pr-after n records prior))))
  (equal (getpropc 'ts-pr-both-complete-scaling-sweeps-establish-the-trained-vector-for-the-residual
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-pr-program-output pc ell pos ram tape)) (after (ts-pr-after 64 records prior)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (ts-pr-complete-p 64 0 pc records prior)
          (ts-pr-agrees-p 0 pc ell pos ram tape prior))
    (ts-pv-output-agrees-p after out tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-projection-scaling-events-match)
