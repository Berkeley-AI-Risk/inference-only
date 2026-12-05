(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-sscan-each-normalization-clock-preserves-every-activation-ram-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe)
          (member-equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) *ts-sscan-sites*))
     (equal (ts-x-word probe (ts-row-state-after prior p)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-sscan-one-row-adds-its-cell-to-the-physical-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let ((x (logext 16 (ts-x-word row prior))))
  (implies (and (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p 8 pc pins prior)
                (equal (ts-sscan-row pins prior) row) (unsigned-byte-p 6 row)
                (unsigned-byte-p 16 (ts-x-word row prior)) (unsigned-byte-p 37 (ts-sscan-ss prior)))
    (equal (ts-sscan-ss (ts-mp-state-at 8 pins prior)) (+ (ts-sscan-ss prior) (* x x))))))
  (equal (getpropc 'ts-sscan-accumulation-clocks-preserve-every-entry-cell
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p n pc pins prior) (unsigned-byte-p 6 probe))
      (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-sscan-one-accumulation-preserves-the-rest-of-the-activation-vector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 64) (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p 8 pc pins prior))
    (equal (ts-sscan-vector n (ts-mp-state-at 8 pins prior)) (ts-sscan-vector n prior))))
  (equal (getpropc 'ts-sscan-the-traversal-adds-the-squares-of-the-original-ram-words
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 64) (member-equal pc (ts-rms-sites nil)) (ts-sscan-aligned-p n pc chunks prior)
               (ts-sscan-defined-p (ts-sscan-vector n prior)) (ts-sscan-sum-in-range n (ts-sscan-ss prior)))
   (equal (ts-sscan-ss (ts-sscan-finish n chunks prior))
          (+ (ts-sscan-ss prior) (ts-sscan-sum-of-squares (ts-sscan-vector n prior))))))
  (equal (getpropc 'ts-sscan-all-sixty-four-rows-compute-the-entry-ram-sum-of-squares
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc (ts-rms-sites nil)) (ts-sscan-aligned-p 64 pc chunks prior)
               (ts-sscan-defined-p (ts-sscan-vector 64 prior)) (equal (ts-sscan-ss prior) 0))
   (equal (ts-sscan-ss (ts-sscan-finish 64 chunks prior)) (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-activation-square-scan-events-match)
