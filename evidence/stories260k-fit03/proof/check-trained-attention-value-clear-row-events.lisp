(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vclear-issue-captures-zero-and-both-attention-ram-planes-receive-it-at-store
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vclear-window 8 head col pins prior) (member-equal plane '(0 1)))
  (equal (svex-eval (ts-row-pack-bits (ts-aw-data :att plane)) (ts-mp-env-at 7 pins prior)) 0)))
  (equal (getpropc 'ts-vclear-nonstore-clocks-preserve-all-attention-words
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env pin prior)))
  (implies (and (not (equal age 7)) (ts-qn-bits-p pin) (ts-factor-clock-p 50 age env)
                (ts-qa-clock-p env) (unsigned-byte-p 9 probe))
   (equal (ts-ard-word :att probe (ts-row-state-after prior pin)) (ts-ard-word :att probe prior)))))
  (equal (getpropc 'ts-vclear-the-eight-clear-clocks-zero-only-the-addressed-attention-word-and-preserve-all-other-initial-words
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-vclear-window 8 head col pins prior) (unsigned-byte-p 9 probe))
  (equal (ts-ard-word :att probe (ts-mp-state-at 8 pins prior))
    (if (equal (ts-ard-index :normalize head col 0) probe) 0 (ts-ard-word :att probe prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-value-clear-row-events-match)
