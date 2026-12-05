(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vnr-one-live-row-writes-the-original-weighted-average-and-preserves-every-other-attention-word
                   'acl2::untranslated-theorem nil (w state))
         '(let ((raw (ts-ard-word :att row prior)) (den (ts-ahead-word :sum 40 (logtail 3 row) prior)))
  (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
      (unsigned-byte-p 56 raw) (unsigned-byte-p 9 probe))
   (equal (ts-ard-word :att probe (ts-mp-state-at 128 pins prior))
      (if (equal probe row) (loghead 56 (s14-div-result-word (loghead 64 (logext 56 raw)) den))
          (ts-ard-word :att probe prior))))))
  (equal (getpropc 'ts-vnr-all-128-clocks-preserve-the-head-denominators
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vnc-row-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
            (natp n) (<= n 128) (unsigned-byte-p 4 head))
   (equal (ts-ahead-word :sum 40 head (ts-mp-state-at n pins prior))
          (ts-ahead-word :sum 40 head prior))))
  (equal (getpropc 'ts-vnr-at-retirement-the-controller-advances-to-the-next-row-or-output-projection
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vnc-row-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior))
    (ts-resreg-state-p (if (< row 63) (ts-vnc-coordinate 0 (1+ row) ell pos limit) (ts-awalk-point 53 0 0 0 0 ell pos limit))
        (nth 128 pins) (ts-mp-state-at 128 pins prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-normalization-row-events-match)
