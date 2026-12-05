(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-awr-a-sixteen-lane-write-replaces-just-the-addressed-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 10 row) (unsigned-byte-p 10 probe) (equal (len lanes) 16)
               (equal (svex-eval base env) (* 16 row)))
  (equal (4vec-concat 16 (4vec-part-select (* 16 probe) 16 (svex-eval (ts-head-activation-install-lanes 16 base lanes old) env)) 0)
         (4vec-concat 16 (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env)
           (4vec-part-select (* 16 probe) 16 (svex-eval old env))) 0))))
  (equal (getpropc 'ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)) (ts-awr-row-p bank probe)
    (ts-qn-bits-p pin) (equal (svex-eval (ts-aw-enable bank plane) (ts-qn-env pin prior)) 0))
  (equal (ts-awr-word bank plane probe (ts-row-state-after prior pin)) (ts-awr-word bank plane probe prior))))
  (equal (getpropc 'ts-awr-an-enabled-write-replaces-only-one-word-of-the-selected-physical-ram-plane
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (w (ts-ard-width bank)))
 (implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)) (ts-awr-row-p bank probe)
    (ts-awr-row-p bank row) (ts-qn-bits-p pin) (equal (svex-eval (ts-aw-enable bank plane) env) 1)
    (equal (svex-eval (ts-aw-base bank plane) env) (* w row)))
  (equal (ts-awr-word bank plane probe (ts-row-state-after prior pin))
     (if (equal row probe) (4vec-concat w (svex-eval (ts-row-pack-bits (ts-aw-data bank plane)) env) 0)
         (ts-awr-word bank plane probe prior))))))
  (equal (getpropc 'ts-awr-the-completed-dot-product-store-writes-the-correct-score-or-attention-word-and-preserves-the-other-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let ((bank (if v :att :score)) (row (ts-awr-destination v head col inner)))
 (implies (and (ts-awr-dot-store-p v head col inner ell pins prior) (ts-awr-row-p bank probe))
   (equal (ts-ard-word bank probe (ts-mp-state-at 8 pins prior))
          (if (equal row probe) (loghead (if v 56 40) (ts-asum-value v head col inner ell prior))
               (ts-ard-word bank probe (ts-mp-state-at 7 pins prior)))) )))
  (equal (getpropc 'ts-awr-all-eight-attention-clocks-write-only-the-selected-row-and-retain-all-other-destination-words-from-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((bank (if v :att :score)))
 (implies (and (ts-awr-dot-store-p v head col inner ell pins prior) (ts-awr-row-p bank probe))
    (equal (ts-ard-word bank probe (ts-mp-state-at 8 pins prior))
           (if (equal probe (ts-awr-destination v head col inner)) (loghead (if v 56 40) (ts-asum-value v head col inner ell prior))
              (ts-ard-word bank probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-write-words-events-match)
