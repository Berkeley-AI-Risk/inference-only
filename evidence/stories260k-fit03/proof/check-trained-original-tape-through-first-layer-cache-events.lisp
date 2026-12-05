(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kwalk-cache-and-attention-instructions-hold-the-physical-sum-operand
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-kwalk-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env))))
  (equal (getpropc 'ts-kwalk-cache-and-attention-clocks-preserve-the-registered-sum
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)))
  (implies (and (ts-qn-bits-p p) (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-kwalk-pcs*)
            (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
   (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior)))))
  (equal (getpropc 'ts-kwalk-each-ordinary-cache-or-attention-clock-advances-the-controller-and-preserves-its-engine-and-register-invariants
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kwalk-clock-p s) (ts-resreg-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-factor-clock-p (nth 2 s) (nth 3 s) (ts-qn-env p prior))
        (ts-resreg-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p)))))
  (equal (getpropc 'ts-kwalk-one-cache-entry-determines-every-clock-through-the-first-attention-instruction
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 512) (ts-rwalk-domain ell pos limit)
       (ts-resreg-state-p (ts-kwalk-coordinate 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-kwalk-coordinate n ell pos limit) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-kwalk-the-512-cache-copy-clocks-reach-the-first-attention-instruction
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rwalk-domain ell pos limit)
    (ts-resreg-state-p (list 1 0 38 0 0 0 0 ell pos limit) (nth 0 pins) prior)
    (ts-nc-live-window-p 512 pins prior))
  (ts-resreg-state-p (list 1 0 40 0 0 0 0 ell pos limit) (nth 512 pins) (ts-mp-state-at 512 pins prior))))
  (equal (getpropc 'ts-kwalk-a-single-cache-entry-aligns-all-eight-clocks-of-each-of-the-64-copies
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-kwalk-start j)))
 (implies (and (ts-kwalk-entry-p ell pos limit pins prior) (unsigned-byte-p 6 j))
   (ts-kcopy-window 8 (ts-kwalk-copy-pc j) (ts-kwalk-copy-row j) ell pos (nthcdr k pins) (ts-mp-state-at k pins prior)))))
  (equal (getpropc 'ts-kwalk-all-source-query-key-and-value-words-hold-through-the-cache-copy
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kwalk-entry-p ell pos limit pins prior) (natp n) (<= n 512) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (equal (ts-fr-word bank probe (ts-mp-state-at n pins prior)) (ts-fr-word bank probe prior))))
  (equal (getpropc 'ts-kwalk-each-cache-copy-writes-the-row-from-the-original-phase-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-kwalk-start j)) (end (ts-kwalk-start (1+ j))) (word (ts-kwalk-source j prior)))
  (implies (and (ts-kwalk-entry-p ell pos limit pins prior) (unsigned-byte-p 6 j) (unsigned-byte-p 40 word)
    (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
   (equal (ts-kcell-bit v b p probe (ts-mp-state-at end pins prior))
     (if (ts-kwalk-hit v b probe j ell pos) (4vec-part-select p 1 word) (ts-kcell-bit v b p probe (ts-mp-state-at k pins prior)))))))
  (equal (getpropc 'ts-kwalk-the-512-clocks-copy-all-original-key-and-value-rows-and-preserve-every-other-cache-bit
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kwalk-entry-p ell pos limit pins prior) (ts-kwalk-binary-sources-p 64 prior)
               (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
  (equal (ts-kcell-bit v b p probe (ts-mp-state-at 512 pins prior))
    (if (ts-kwalk-page-p b probe ell pos) (4vec-part-select p 1 (ts-fr-word (if v :v :k) (loghead 5 probe) prior))
      (ts-kcell-bit v b p probe prior)))))
  (equal (getpropc 'ts-kwalk-the-original-tape-fills-the-first-layer-cache-and-reaches-attention-after-109976-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 109976 pins prior)) (start (ts-mp-state-at 109464 pins prior)))
  (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
   (and (equal (ts-kcell-bit v b p probe out)
      (if (ts-kwalk-page-p b probe 0 pos) (4vec-part-select p 1 (ts-kwalk-model-word (if v :v :k) (loghead 5 probe) pos ram tape))
        (ts-kcell-bit v b p probe start)))
    (ts-resreg-state-p (list 1 0 40 0 0 0 0 0 pos limit) (nth 109976 pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-original-tape-through-first-layer-cache-events-match)
