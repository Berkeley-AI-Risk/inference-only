(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-pv-only-the-six-projection-writers-can-change-an-output-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe) (unsigned-byte-p 8 pc) (not (member-equal pc *ts-proj-writers*)))
    (equal (ts-addr-projection-word probe (ts-row-state-after prior p)) (ts-addr-projection-word probe prior)))))
  (equal (getpropc 'ts-pv-any-residual-row-preserves-the-entire-original-projection
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ap-row-p pc row adds clips prior) (unsigned-byte-p 6 probe))
    (equal (ts-addr-projection-word probe (ts-ap-after-row adds clips prior)) (ts-addr-projection-word probe prior))))
  (equal (getpropc 'ts-pv-a-fitted-row-retains-the-model-projection-and-establishes-the-updated-residual-vector
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ap-row-p pc row adds clips prior) (ts-ref-x-ram-agrees-p prior ram tape) (ts-pv-output-agrees-p prior ram tape))
    (let ((after (ts-ap-after-row adds clips prior)) (out (ts-pv-reference-step row ell pos ram tape)))
      (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)))))
  (equal (getpropc 'ts-pv-the-fitted-residual-loop-refines-the-executable-program-for-every-row
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-pv-after n records prior)) (next (acl2::s14-residual-run n row ell pos ram (acl2::stories260k-fixed-rom) tape)))
 (implies (and (natp n) (ts-pv-rows-p n row pc records prior) (ts-ref-x-ram-agrees-p prior ram tape) (ts-pv-output-agrees-p prior ram tape))
   (and (ts-ref-x-ram-agrees-p after next tape) (ts-pv-output-agrees-p after next tape)))))
  (equal (getpropc 'ts-pv-all-sixty-four-physical-residuals-match-the-original-transformer-block
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom)) (b (acl2::s14-residual-block ell pos))
        (next (acl2::tp-run-block (acl2::tp-count b) b ram rom tape)) (after (ts-pv-after 64 records prior)))
 (implies (and (ts-pv-rows-p 64 0 pc records prior) (ts-ref-x-ram-agrees-p prior ram tape) (ts-pv-output-agrees-p prior ram tape))
   (and (ts-ref-x-ram-agrees-p after next tape) (ts-pv-output-agrees-p after next tape)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-projection-residual-frame-events-match)
