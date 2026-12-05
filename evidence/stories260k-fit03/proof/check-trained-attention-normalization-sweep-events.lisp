(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vns-normalization-sweep-produces-the-exact-rounded-attention-values-and-reaches-output-projection
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((clocks (* 128 n)) (end (+ row n)) (st (ts-mp-state-at clocks pins prior)))
  (implies (and (ts-vns-entry-p row ell pos limit pins prior) (natp n) (<= end 64)
       (ts-nc-live-window-p clocks pins prior) (unsigned-byte-p 9 probe) (unsigned-byte-p 4 head))
   (and (equal (ts-ard-word :att probe st)
        (if (and (<= row probe) (< probe end)) (ts-vns-normalized probe prior) (ts-ard-word :att probe prior)))
      (equal (ts-ahead-word :sum 40 head st) (ts-ahead-word :sum 40 head prior))
      (ts-resreg-state-p (if (< end 64) (ts-vnc-coordinate 0 end ell pos limit)
                           (ts-awalk-point 53 0 0 0 0 ell pos limit))
         (nth clocks pins) st)))))
  (equal (getpropc 'ts-vns-value-accumulation-and-8192-normalization-clocks-reach-the-original-weighted-average-vector
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-vwalk-span pos)) (end (+ start 8192)) (out (ts-mp-state-at end pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior)
        (ts-vdot-inputs-through 7 pos 7 ell pos prior) (ts-vns-heads-ready-p 8 prior)
        (ts-nc-live-window-p end pins prior) (unsigned-byte-p 9 probe))
   (and (equal (ts-ard-word :att probe out)
          (if (< probe 64) (ts-vns-fold-result probe ell pos prior)
             (ts-ard-word :att probe prior)))
        (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 ell pos limit) (nth end pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-normalization-sweep-events-match)
