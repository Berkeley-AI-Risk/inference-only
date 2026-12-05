(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-wd-both-macs-get-their-accumulator-from-the-original-addressed-cell
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(54 85)) (ts-wd-window-p 8 pc row pins prior))
   (equal (svex-eval (ts-mw-accumulator-input pc) (ts-mp-env-at 2 pins prior)) (ts-addr-projection-word row prior))))
  (equal (getpropc 'ts-wd-the-two-projection-macs-update-the-selected-memory-row-with-the-signed-dot-step
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((acc (ts-addr-projection-word row prior)) (pair (ts-wd-input-pair pc pins prior)))
 (implies (and (member-equal pc '(54 85)) (ts-wd-window-p 8 pc row pins prior)
               (ts-wd-known-operands-p pc pins prior) (unsigned-byte-p 40 acc) (unsigned-byte-p 6 probe))
    (equal (ts-addr-projection-word probe (ts-mp-state-at 8 pins prior))
       (if (equal probe row) (ts-wd-step acc pair) (ts-addr-projection-word probe prior))))))
  (equal (getpropc 'ts-wd-a-sequence-of-fitted-macs-computes-the-reference-dot-and-preserves-other-rows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(54 85)) (ts-wd-run-p pairs pc row chunks prior)
          (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (integerp acc)
          (equal (ts-addr-projection-word row prior) (loghead 40 acc)))
   (equal (ts-addr-projection-word probe (ts-wd-after pairs chunks prior))
      (if (equal probe row) (loghead 40 (acl2::s14-dot-scan pairs acc)) (ts-addr-projection-word probe prior)))))
  (equal (getpropc 'ts-wd-a-complete-trained-output-row-produces-the-dot-used-by-the-divider
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((pairs (ts-wd-trained-pairs pc ell row ram tape))
        (after (ts-wd-after pairs chunks prior))
        (dot (ts-pr-dot pc ell row ram tape)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe)
               (equal (ts-addr-projection-word row prior) 0)
               (ts-wd-run-p pairs (ts-wd-mac pc) row chunks prior))
    (and (equal (ts-addr-projection-word probe after)
                (if (equal probe row) (loghead 40 dot) (ts-addr-projection-word probe prior)))
         (signed-byte-p 40 dot)
         (equal (logext 40 (ts-addr-projection-word row after)) dot)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-dot-accumulation-events-match)
