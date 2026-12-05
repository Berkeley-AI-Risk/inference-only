(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vnw-both-attention-ram-planes-receive-the-rounded-quotient-bits
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-vnd-retire-p env) (unsigned-byte-p 64 word) (member-equal plane '(0 1)))
  (equal (svex-eval (ts-row-pack-bits (ts-aw-data :att plane)) env)
         (loghead (ts-aw-plane-width t plane) (logtail (ts-aw-plane-shift t plane) word))))))
  (equal (getpropc 'ts-vnw-before-the-quotient-store-all-512-attention-words-are-preserved
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env pin prior)))
 (implies (and (equal pc 52) (not (and (equal pc 52) (equal age 127))) (ts-qn-bits-p pin)
      (ts-factor-clock-p pc age env) (ts-qa-clock-p env) (unsigned-byte-p 9 probe))
   (equal (ts-ard-word :att probe (ts-row-state-after prior pin)) (ts-ard-word :att probe prior)))))
  (equal (getpropc 'ts-vnw-the-rounded-quotient-replaces-exactly-the-addressed-fifty-six-bit-attention-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-qn-bits-p pin) (ts-qa-clock-p env) (ts-vnd-retire-p env) (ts-aw-addr-p 52 head col 0 env)
               (unsigned-byte-p 64 word) (unsigned-byte-p 9 probe))
    (equal (ts-ard-word :att probe (ts-row-state-after prior pin))
       (if (equal probe (ts-ard-index :normalize head col 0)) (loghead 56 word) (ts-ard-word :att probe prior))))))
  (equal (getpropc 'ts-vnw-the-defined-saved-sum-register-supplies-the-divider-mux-bit
                   'acl2::untranslated-theorem nil (w state))
         '(implies (unsigned-byte-p 48 (ts-ff-frame-sum prior))
    (unsigned-byte-p 1 (svex-eval (ts-vnd-saved-low) (ts-qn-env pin prior)))))
  (equal (getpropc 'ts-vnw-the-original-weighted-value-and-head-sum-determine-the-physical-quotient-store
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-pr-fetch-state read hold prior))
        (last (ts-vnd-retiring issue digits terminal held start))
        (raw (ts-ard-word :att row prior))
        (den (ts-ahead-word :sum 40 (logtail 3 row) prior))
        (env (ts-qn-env store last)))
  (implies (and (ts-ard-read-p :normalize 52 row 0 0 read hold prior) (ts-hraw-read-p 52 row read hold prior)
       (unsigned-byte-p 56 raw) (unsigned-byte-p 38 den) (posp den)
       (unsigned-byte-p 48 (ts-ff-frame-sum start))
       (ts-vnd-window-p issue digits terminal held store start) (ts-qa-clock-p env)
       (ts-aw-addr-p 52 row 0 0 env) (unsigned-byte-p 9 probe))
   (equal (ts-ard-word :att probe (ts-row-state-after last store))
      (if (equal probe row) (loghead 56 (s14-div-result-word (loghead 64 (logext 56 raw)) den))
          (ts-ard-word :att probe last))))))
  (equal (getpropc 'ts-vnw-a-normalization-clock-preserves-each-original-head-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env pin prior)))
  (implies (and (ts-factor-clock-p 52 age env) (ts-qa-clock-p env)
                (ts-qn-bits-p pin) (unsigned-byte-p 4 head))
   (equal (ts-ahead-word :sum 40 head (ts-row-state-after prior pin))
          (ts-ahead-word :sum 40 head prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-normalization-store-events-match)
