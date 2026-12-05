(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ed-an-ordinary-clock-advances-the-controller-and-retains-both-engines-and-fault-flags
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ed-ordinary-clock-p s)
      (ts-tailroot-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
    (ts-tailroot-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p))))
  (equal (getpropc 'ts-ed-one-entry-determines-the-tape-and-embedding-controller-through-all-520-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 520) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
     (ts-tailroot-state-p (ts-ed-coordinate 0 pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-tailroot-state-p (ts-ed-coordinate n pos limit) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-ed-the-complete-embedding-vector-reaches-first-layer-normalization-on-one-history
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((token (ts-ed-token-at 8 pins prior)) (after (ts-mp-state-at 520 pins prior))
        (expected (acl2::tp-read (list :rom :emb 0 token probe) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-ed-entry-p pos limit pins prior) (unsigned-byte-p 9 token) (unsigned-byte-p 6 probe))
    (and (equal (ts-x-word probe after) (loghead 16 expected))
         (equal (ts-ed-token-at 520 pins prior) token)
         (ts-tailroot-state-p (list 1 0 2 0 0 0 0 0 pos limit) (nth 520 pins) after)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-embedding-all-coordinates-events-match)
