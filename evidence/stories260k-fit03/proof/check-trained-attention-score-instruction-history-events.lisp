(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-aslot-each-score-component-and-clear-has-a-unique-clock-in-the-live-pin-history
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((i (ts-aslot-offset pc age head col inner pos)) (env (ts-mp-env-at i pins prior)))
  (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-awalk-active-p pc age head col inner ell pos limit))
   (and (ts-resreg-state-p (ts-awalk-point pc age head col inner ell pos limit) (nth i pins) (ts-mp-state-at i pins prior))
        (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) env) 0)))))
  (equal (getpropc 'ts-aslot-the-eight-clocks-for-an-arbitrary-score-component-establish-its-complete-physical-write-window
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-aslot-start head col inner pos)) (ps (nthcdr k pins)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-aslot-dot-p head col inner ell pos limit)
                (ts-aslot-binary-words-p head col inner ell st))
    (ts-awr-dot-store-p nil head col inner ell ps st))))
  (equal (getpropc 'ts-aslot-every-score-mac-writes-the-signed-update-at-its-exact-clock-and-preserves-all-other-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-aslot-start head col inner pos)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-aslot-dot-p head col inner ell pos limit)
                (ts-aslot-binary-words-p head col inner ell st) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at (+ k 8) pins prior))
      (if (equal probe (ts-awr-destination nil head col inner))
        (loghead 40 (ts-asum-value nil head col inner ell st))
        (ts-ard-word :score probe st))))))
  (equal (getpropc 'ts-aslot-the-traversal-entry-follows-from-the-original-trained-tape
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 (ts-awalk-span pos)) pins prior))
  (ts-aslot-entry-p 0 pos limit (nthcdr 109976 pins) (ts-mp-state-at 109976 pins prior))))
  (equal (getpropc 'ts-aslot-the-trained-tape-determines-each-score-update-from-the-three-words-at-its-instruction-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-aslot-start head col inner pos)) (st (ts-mp-state-at (+ 109976 k) pins prior)))
  (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 (ts-awalk-span pos)) pins prior)
                (ts-aslot-dot-p head col inner 0 pos limit) (ts-aslot-binary-words-p head col inner 0 st) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at (+ 109976 (+ k 8)) pins prior))
      (if (equal probe (ts-awr-destination nil head col inner))
        (loghead 40 (ts-asum-value nil head col inner 0 st)) (ts-ard-word :score probe st))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-score-instruction-history-events-match)
