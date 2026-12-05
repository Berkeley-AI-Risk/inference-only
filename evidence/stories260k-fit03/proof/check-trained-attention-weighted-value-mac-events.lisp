(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vmac-each-causal-product-has-its-exact-eight-clocks-on-the-original-history
                   'acl2::untranslated-theorem nil (w state))
         '(let ((clock (ts-vmac-time age head col inner pos)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior)
                (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 3 age))
    (and (ts-resreg-state-p (ts-vwalk-point 51 age head col inner ell pos limit)
              (nth clock pins) (ts-mp-state-at clock pins prior))
         (ts-qn-bits-p (nth clock pins))
         (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at clock pins prior)) 0)))))
  (equal (getpropc 'ts-vmac-the-eight-clocks-for-an-arbitrary-weighted-value-component-establish-its-complete-physical-write-window
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-vmac-start head col inner pos)) (ps (nthcdr k pins)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
                (ts-vmac-binary-words-p head col inner ell st))
    (ts-awr-dot-store-p t head col inner ell ps st))))
  (equal (getpropc 'ts-vmac-every-weighted-value-mac-writes-the-signed-update-at-its-exact-clock-and-preserves-all-other-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-vmac-start head col inner pos)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
                (ts-vmac-binary-words-p head col inner ell st) (unsigned-byte-p 9 probe))
   (equal (ts-ard-word :att probe (ts-mp-state-at (+ k 8) pins prior))
      (if (equal probe (ts-awr-destination t head col inner))
        (loghead 56 (ts-asum-value t head col inner ell st))
        (ts-ard-word :att probe st))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-weighted-value-mac-events-match)
