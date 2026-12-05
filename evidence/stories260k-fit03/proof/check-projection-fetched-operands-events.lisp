(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-pair-read-coordinates-select-the-original-matrix-weight
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((mac (ts-wd-mac pc)) (read (ts-mp-env-at 0 pins prior)) (hold (ts-mp-env-at 1 pins prior))
        (gatep (ts-pair-gate-p pc)))
  (implies (ts-pair-coordinates-p pc ell row column pins prior)
    (and (member-equal mac *ts-mw-sites*) (equal mac (if gatep 85 54))
      (ts-wr-coordinates-p mac read) (ts-ac-clock-p gatep 0 column read) (ts-ac-clock-p gatep 1 column hold)
      (equal (ts-wb-tensor-address mac read) (ts-pair-weight-address pc ell row column))
      (acl2::s14-model-index-p (ts-pair-weight-address pc ell row column) acl2::*s14-learned-dimensions*)))))
  (equal (getpropc 'ts-pair-projection-issue-operands-are-the-two-executable-tensor-reads
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((mac (ts-wd-mac pc)) (issue (ts-mp-env-at 2 pins prior)))
   (implies (and (ts-pair-coordinates-p pc ell row column pins prior) (ts-pair-source-agrees-p pc column prior ram tape))
     (and (unsigned-byte-p 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
          (unsigned-byte-p 16 (svex-eval (ts-mw-activation mac) issue))
          (equal (ts-wd-input-pair mac pins prior) (ts-pair-reference pc ell row column ram tape))))))
  (equal (getpropc 'ts-pair-the-scheduled-fetches-supply-every-operand-of-the-reference-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-pair-input-windows-p n pc ell row column chunks prior ram tape)
   (ts-wd-run-p
     (acl2::s14-project-terms n column (ts-pr-weights pc) (ts-pr-input-bank pc) ell row ram (acl2::stories260k-fixed-rom) tape)
     (ts-wd-mac pc) row chunks prior)))
  (equal (getpropc 'ts-pair-both-projections-compute-the-trained-row-from-source-ram-and-the-immutable-coefficients
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((pairs (ts-wd-trained-pairs pc ell row ram tape)) (after (ts-wd-after pairs chunks prior))
        (dot (ts-pr-dot pc ell row ram tape)))
  (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe)
       (equal (ts-addr-projection-word row prior) 0)
       (ts-pair-input-windows-p (ts-pr-columns pc) pc ell row 0 chunks prior ram tape))
    (and (equal (ts-addr-projection-word probe after)
                (if (equal probe row) (loghead 40 dot) (ts-addr-projection-word probe prior)))
         (signed-byte-p 40 dot)
         (equal (logext 40 (ts-addr-projection-word row after)) dot)))))
  (equal (getpropc 'ts-pair-all-scheduled-source-reads-supply-the-trained-matrix
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-pair-rows-p n row pc ell ram tape rows prior) (ts-wv-rows-p n row pc ell ram tape rows prior)))
  (equal (getpropc 'ts-pair-the-complete-output-projections-match-the-program-from-source-ram-and-immutable-weights
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
  (implies (and (ts-pr-program-input-p pc ell ram tape)
           (ts-ps-clear-rows-p 64 (ts-wv-clear-pc pc) 0 clears prior)
           (ts-pair-rows-p 64 0 pc ell ram tape rows cleared) (ts-pr-complete-p 64 0 pc scales products))
    (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-fetched-operands-events-match)
