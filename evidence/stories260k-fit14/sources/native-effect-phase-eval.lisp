(in-package "SV")
(include-book "native-effect-slot-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defthmd s14-event-routed-eval-int
 (implies (integerp k) (equal (svex-eval k env) k))
 :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-fix 4vec-p))))
(defthmd s14-event-routed-vg-equal
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-===
                       4vec-equiv 4vec-concat 4vec-fix 4vec-p 4vec->upper 4vec->lower 2vec-p 2vec->val bool->vec))))
(defthmd s14-event-routed-vg-less
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
  (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-<
                       4vec-concat 4vec-fix 4vec-p 4vec->upper 4vec->lower 2vec-p 2vec->val bool->vec))))
(defthmd s14-event-routed-conjoin-selected-bit
 (implies (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1))
   (equal (svex-eval (svex-call 'bitand (list a b)) env) 1))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand))))
(defthmd s14-event-routed-old-terms-eval
 (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term)))))
(defthmd s14-event-routed-nth-of-terms
 (implies (and (natp i) (< i (len terms)))
    (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth))))
(defthmd s14-event-routed-old-field-of-environment
 (implies (and (natp i) (< i 10))
    (equal (svex-eval (nth i (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth i (m5d-vg-cursor-view env))))
 :hints (("Goal" :use ((:instance s14-event-routed-old-terms-eval (rows *m5d-vg-cursor-fields*))
                        (:instance s14-event-routed-nth-of-terms (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*))))
     :in-theory (union-theories '(s14-event-routed-old-terms-eval m5d-vg-cursor-view (:e len) (:e m5d-vg-prior-terms))
              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-event-routed-reset-limit-is-the-public-bit
 (implies (bitp (svex-env-lookup "service_rst_n" env))
   (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env) (svex-env-lookup "service_rst_n" env)))
 :hints (("Goal" :in-theory (enable bitp s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat))))
(defthmd s14-event-routed-one-base
 (equal (s14-snapshot-state-env prior rst rx) (s14-public-native-base rst rx prior))
 :hints (("Goal" :in-theory (union-theories '(s14-snapshot-state-env s14-public-native-base s14-public-base-env) (theory 'minimal-theory)))))
(defthmd s14-event-routed-one-pre
 (equal (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)) (s14-public-native-pre prior rst rx))
 :hints (("Goal" :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
    mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))
