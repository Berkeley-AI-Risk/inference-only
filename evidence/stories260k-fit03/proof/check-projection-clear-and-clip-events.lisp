(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ps-each-clear-and-clipping-clock-delivers-its-data-transfer
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ps-ready-p pc age env) (or (ts-ps-clip-p pc) (not (member-equal age '(0 1))))
      (unsigned-byte-p 64 word) (equal (ts-ps-current pc age env) (ts-ps-expected pc age word)))
   (equal (svex-eval (if (ts-ps-clip-p pc) (ts-ps-clip-output age t) (ts-ps-clear-output age t)) env)
          (svex-eval (if (ts-ps-clip-p pc) (ts-ps-clip-output age nil) (ts-ps-clear-output age nil)) env))))
  (equal (getpropc 'ts-ps-each-physical-clock-transports-the-original-projection-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-ps-ready-p pc age before) (unsigned-byte-p 64 word)
            (equal (ts-ps-current pc age before) (ts-ps-expected pc age word)))
    (if (equal age 7) (equal (svex-eval (ts-head-score-word-form "head_score" 40) before) (ts-ps-reference pc word))
        (equal (ts-ps-current pc (1+ age) after) (ts-ps-expected pc (1+ age) word))))))
  (equal (getpropc 'ts-ps-both-projections-clear-or-clip-the-addressed-word-and-preserve-all-other-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((at (ts-mp-env-at 0 pins prior))
        (word (if (ts-ps-clip-p pc) (svex-eval (ts-norm-a "a_q" nil) at) 0)))
  (implies (and (ts-ps-window-p 8 pc row pins prior) (unsigned-byte-p 6 probe) (unsigned-byte-p 64 word))
     (equal (ts-addr-projection-word probe (ts-mp-state-at 8 pins prior))
            (if (equal row probe) (ts-ps-reference pc word) (ts-addr-projection-word probe prior))))))
  (equal (getpropc 'ts-ps-a-clear-prefix-zeroes-exactly-its-visited-projection-rows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (natp row) (unsigned-byte-p 6 probe) (member-equal pc '(53 84))
           (ts-ps-clear-rows-p n pc row chunks prior))
   (equal (ts-addr-projection-word probe (ts-sscan-finish n chunks prior))
          (if (and (<= row probe) (< probe (+ row n))) 0 (ts-addr-projection-word probe prior)))))
  (equal (getpropc 'ts-ps-both-trained-output-projections-initialize-all-sixty-four-accumulators-to-zero
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(53 84)) (ts-ps-clear-rows-p 64 pc 0 chunks prior) (unsigned-byte-p 6 probe))
  (equal (ts-addr-projection-word probe (ts-sscan-finish 64 chunks prior)) 0)))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-clear-and-clip-events-match)
