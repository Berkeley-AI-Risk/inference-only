(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-aclr-issue-captures-zero-and-all-three-score-ram-planes-receive-it-at-store
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-aclr-window 8 head col pins prior) (member-equal plane '(0 1 2)))
  (equal (svex-eval (ts-row-pack-bits (ts-aw-data :score plane)) (ts-mp-env-at 7 pins prior)) 0)))
  (equal (getpropc 'ts-aclr-preparation-clocks-outside-score-store-preserve-all-1024-score-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env pin prior)))
 (implies (and (member-equal pc '(40 41 42)) (not (and (equal pc 42) (equal age 7))) (ts-qn-bits-p pin)
      (ts-factor-clock-p pc age env) (ts-qa-clock-p env) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-row-state-after prior pin)) (ts-ard-word :score probe prior)))))
  (equal (getpropc 'ts-aclr-the-eight-clear-clocks-zero-only-the-addressed-score-and-preserve-all-other-initial-words
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-aclr-window 8 head col pins prior) (unsigned-byte-p 10 probe))
  (equal (ts-ard-word :score probe (ts-mp-state-at 8 pins prior))
    (if (equal (ts-ard-index :score head col 0) probe) 0 (ts-ard-word :score probe prior)))))
  (equal (getpropc 'ts-aclr-every-causal-score-address-is-cleared-at-its-clock-with-all-other-rows-intact
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-aclr-start head col pos)))
  (implies (and (ts-aclr-domain head col ell pos limit) (ts-aslot-entry-p ell pos limit pins prior) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at (+ k 8) pins prior))
      (if (equal (ts-ard-index :score head col 0) probe) 0 (ts-ard-word :score probe (ts-mp-state-at k pins prior)))))))
  (equal (getpropc 'ts-aclr-the-score-clear-sweep-preserves-unvisited-words-and-zeros-all-visited-causal-rows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-aclr-domain head col ell pos limit) (ts-aslot-entry-p ell pos limit pins prior) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at (+ (ts-aclr-start head col pos) 8) pins prior))
      (if (ts-aclr-passed probe head col pos) 0 (ts-ard-word :score probe prior)))))
  (equal (getpropc 'ts-aclr-the-first-score-mac-starts-with-every-causal-score-zero-and-every-other-score-unchanged
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-aslot-entry-p ell pos limit pins prior) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at (ts-aclr-end pos) pins prior))
      (if (<= (loghead 7 probe) pos) 0 (ts-ard-word :score probe prior)))))
  (equal (getpropc 'ts-aclr-the-original-tape-initializes-all-causal-scores-before-the-first-dot-product
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 (ts-awalk-span pos)) pins prior)
               (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at (+ 109976 (ts-aclr-end pos)) pins prior))
      (if (<= (loghead 7 probe) pos) 0 (ts-ard-word :score probe (ts-mp-state-at 109976 pins prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-score-initialization-events-match)
