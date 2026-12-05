(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vtx-any-clock-interval-without-an-activation-store-preserves-all-residual-words
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vtx-read-only-span-p n pins prior) (unsigned-byte-p 6 probe) (natp n))
  (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-vtx-the-512-cache-copy-clocks-hold-every-residual-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kwalk-entry-p ell pos limit pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at 512 pins prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-vtx-the-full-score-traversal-holds-every-residual-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-aslot-entry-p ell pos limit pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at (ts-awalk-span pos) pins prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-vtx-score-scaling-and-head-maximum-clocks-hold-every-residual-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vtk-scale-entry-p ell pos limit pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at (ts-scale-span pos) pins prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-vtxp-the-probability-sweep-preserves-every-original-residual-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-probs-inputs-through 7 pos pos prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at (ts-probs-span pos) pins prior))
          (ts-x-word probe prior))))
  (equal (getpropc 'ts-vtx-value-clear-and-accumulation-clocks-hold-every-residual-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vframe-entry-p ell pos limit pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at (ts-vwalk-span pos) pins prior)) (ts-x-word probe prior))))
  (equal (getpropc 'ts-vtxn-all-attention-normalization-rows-hold-every-original-residual-word
                   'acl2::untranslated-theorem nil (w state))
         '(let ((clocks (* 128 n)))
  (implies (and (ts-vns-entry-p row ell pos limit pins prior) (natp n) (<= (+ row n) 64)
                (ts-nc-live-window-p clocks pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at clocks pins prior)) (ts-x-word probe prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-residual-frame-events-match)
