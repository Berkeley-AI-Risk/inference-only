(in-package "SV")
(include-book "native-effect-store-sites" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-store-site-cursor-p (pc view)
 (let ((i (nth 4 view)) (j (nth 5 view)) (ell (nth 7 view)) (pos (nth 8 view)))
  (and (equal (nth 0 view) 1) (equal (nth 1 view) 0) (equal (nth 2 view) (nfix pc))
       (equal (nth 3 view) (car (s14-effect-store-site pc))) (natp ell) (< ell 5)
       (cond ((member-equal pc '(38 39)) (and (natp i) (< i 32)))
             ((member-equal pc '(43 51)) (and (natp i) (< i 8) (natp j) (natp pos) (<= j pos)))
             (t t)))))
(defund s14-store-original-port (pc view)
 (nth (if (equal (nth 7 view) 4) 2 1) (s14-effect-store-site pc)))
(local (defthmd s14-store-eval-int
 (implies (integerp k) (equal (svex-eval k env) k))
 :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-fix 4vec-p)))))
(local (defthmd s14-store-vg-equal
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-===
                       4vec-equiv 4vec-concat 4vec-fix 4vec-p 4vec->upper 4vec->lower 2vec-p 2vec->val bool->vec)))))
(local (defthmd s14-store-vg-less
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
  (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-<
                       4vec-concat 4vec-fix 4vec-p 4vec->upper 4vec->lower 2vec-p 2vec->val bool->vec)))))
(local (defthmd s14-store-conjoin-selected-bit
 (implies (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1))
   (equal (svex-eval (svex-call 'bitand (list a b)) env) 1))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand)))))
(local (defthmd s14-store-old-terms-eval
 (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term))))))
(local (defthmd s14-store-nth-of-terms
 (implies (and (natp i) (< i (len terms)))
    (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd s14-store-old-field-of-environment
 (implies (and (natp i) (< i 10))
    (equal (svex-eval (nth i (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth i (m5d-vg-cursor-view env))))
 :hints (("Goal" :use ((:instance s14-store-old-terms-eval (rows *m5d-vg-cursor-fields*))
                        (:instance s14-store-nth-of-terms (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*))))
     :in-theory (union-theories '(s14-store-old-terms-eval m5d-vg-cursor-view (:e len) (:e m5d-vg-prior-terms))
              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthm s14-store-any-final-age-is-an-integer
 (or (equal (car (s14-effect-store-site pc)) 7) (equal (car (s14-effect-store-site pc)) 127))
 :hints (("Goal" :in-theory (enable s14-effect-store-site))) :rule-classes nil))
(local (defthmd s14-store-final-age-is-a-number
 (integerp (car (s14-effect-store-site pc)))
 :hints (("Goal" :use s14-store-any-final-age-is-an-integer :in-theory (theory 'minimal-theory)))))
(local (defthmd s14-store-site-select-returns-the-true-side
 (implies (and (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env) 1)
               (equal (svex-eval (s14-public-pre-contact "chip/service/n216_7") env) 1)
               (equal (svex-eval (s14-public-pre-contact "chip/service/done_Z") env) 0)
               (s14-store-site-cursor-p pc (m5d-vg-cursor-view env)))
          (equal (svex-eval (s14-effect-writeback-select pc term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(s14-effect-writeback-select s14-store-site-cursor-p
        s14-effect-fit-selects-on-real-four-valued-equality s14-store-conjoin-selected-bit m5d-vg-all
        s14-store-vg-equal s14-store-vg-less s14-store-old-field-of-environment s14-store-eval-int
        (:type-prescription nfix) s14-store-final-age-is-a-number natp (:e natp) (:e endp) endp (:e integerp)
        (:e <) car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-store-data-at-layer
 (equal (svex-eval (s14-effect-writeback-expected pc) env)
        (s14-effect-store-one-hot (s14-store-original-port pc (m5d-vg-cursor-view env))))
 :hints (("Goal" :use ((:instance s14-store-old-field-of-environment (i 7)))
   :in-theory (union-theories '(s14-effect-writeback-expected s14-store-original-port
           s14-effect-fit-selects-on-real-four-valued-equality (:e s14-public-previous-term) (:e m5d-vg-prior-terms) (:e nth)
           (:e natp) (:e <) s14-store-eval-int (:type-prescription s14-effect-store-one-hot) (:e integerp))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-store-reset-limit-is-the-public-bit
 (implies (bitp (svex-env-lookup "service_rst_n" env))
   (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env) (svex-env-lookup "service_rst_n" env)))
 :hints (("Goal" :in-theory (enable bitp s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd s14-store-one-base
 (equal (s14-snapshot-state-env prior rst rx) (s14-public-native-base rst rx prior))
 :hints (("Goal" :in-theory (union-theories '(s14-snapshot-state-env s14-public-native-base s14-public-base-env) (theory 'minimal-theory))))))
(local (defthmd s14-store-one-pre
 (equal (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)) (s14-public-native-pre prior rst rx))
 :hints (("Goal" :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
    mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-store-classify-legal-one-hot
 (equal (s14-snapshot-classify-strobes (s14-effect-store-one-hot i)) (s14-effect-store-one-hot i))
 :hints (("Goal" :in-theory (enable s14-snapshot-classify-strobes s14-effect-store-one-hot)))))
(defthmd s14-store-actual-94-strobe-sample-selects-only-the-original-write-bank-at-all-sites
 (let ((pre (s14-public-native-pre prior 1 rx)) (view (m5d-vg-cursor-view prior)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
       (member-equal pc (reverse (s14-native-enable-site-range 104))) (s14-store-site-cursor-p pc view)
       (equal (svex-env-lookup "chip/service/n216_7" pre) 1) (equal (svex-env-lookup "chip/service/done_Z" pre) 0))
    (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* pre)
           (s14-effect-store-one-hot (s14-store-original-port pc view)))))
 :hints (("Goal" :use ((:instance s14-effect-every-native-writeback-selects-the-original-single-destination-at-all-104-sites
           (env (s14-public-native-base 1 rx prior)))
       (:instance s14-non-exp-cursor-mask-follows-from-fitted-prior-state (rst 1))
       (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
       (:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1))
       (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/done_Z") (rst 1))
       (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n216_7") (rst 1))
       (:instance s14-the-original-94-strobe-observer-is-a-function-of-only-low-clock-board-state (rst 1)))
    :in-theory (union-theories '(s14-effect-writeback-sides s14-store-site-select-returns-the-true-side
          s14-store-data-at-layer s14-store-reset-limit-is-the-public-bit s14-store-one-base s14-store-one-pre
          s14-native-non-exp-cursor-mask-known s14-store-classify-legal-one-hot (:e s14-native-strobe-catalog)
          (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) (:e assoc-equal) (:e bitp) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
