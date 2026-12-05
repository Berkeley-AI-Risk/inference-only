(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fw-every-instruction-outside-the-three-normalizers-preserves-all-normalized-activation-cells
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
 (implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe) (unsigned-byte-p 8 pc) (not (member-equal pc *ts-fw-norm-writers*)))
     (equal (ts-head-activation-column-word probe (ts-row-state-after prior p)) (ts-head-activation-column-word probe prior)))))
  (equal (getpropc 'ts-fw-gate-and-up-macs-add-the-trained-product-to-the-original-cell-and-retain-every-other-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let ((acc (ts-gw-word (equal pc 68) row prior)))
 (implies (and (member-equal pc '(68 72)) (booleanp gatep) (unsigned-byte-p 9 probe)
       (ts-fu-coordinate-p pc ell row col pins prior) (ts-fw-slot-p 8 pc row pins prior)
       (unsigned-byte-p 40 acc) (unsigned-byte-p 16 (ts-head-activation-column-word col prior)))
   (equal (ts-gw-word gatep probe (ts-mp-state-at 8 pins prior))
      (if (and (equal gatep (equal pc 68)) (equal probe row))
         (loghead 40 (+ acc (ts-fw-increment pc ell row col ram tape prior))) (ts-gw-word gatep probe prior))))))
  (equal (getpropc 'ts-fw-gate-and-up-multiplications-preserve-the-normalized-vector-and-original-residual
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(68 72)) (unsigned-byte-p 6 probe) (natp n) (ts-fw-slot-p n pc row pins prior))
    (and (equal (ts-head-activation-column-word probe (ts-mp-state-at n pins prior)) (ts-head-activation-column-word probe prior))
         (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-gate-up-accumulation-events-match)
