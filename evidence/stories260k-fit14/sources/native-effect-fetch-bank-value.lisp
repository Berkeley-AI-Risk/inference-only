(in-package "SV")
(include-book "native-effect-fetch-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-bank-expression-nth-of-the-board-ordered-fields
 (implies (and (natp i) (< i (len terms)))
    (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd s14-bank-upper-four-measured-weight-bits
 (implies (integerp (svex-eval a env))
    (equal (svex-eval (s14-public-limit-term 4 (svex-call 'rsh (list 14 a))) env)
           (loghead 4 (logtail 14 (svex-eval a env)))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply
           4vec-rsh 4vec-shift-core 4vec-concat 4vec-fix 4vec-p 4vec->upper 4vec->lower 2vec-p 2vec->val logtail)))))
(local (defthmd s14-bank-signed-value-of-the-64-fitted-operand-bits
 (implies (integerp (svex-eval a env))
    (equal (svex-eval (svex-call 'signx (list 64 a)) env) (logext 64 (svex-eval a env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext 4vec-fix 4vec-p
          4vec->upper 4vec->lower 2vec-p 2vec->val)))))
(local (defthmd s14-bank-coded-exp-comparison
 (implies (integerp (svex-eval a env))
    (equal (svex-eval (svex-call '? (list (m5d-vg-test '< (svex-call 'signx (list 64 a)) 4096) 0 1)) env)
           (if (< (logext 64 (svex-eval a env)) 4096) 0 1)))
 :hints (("Goal" :in-theory (e/d (s14-event-routed-vg-less s14-bank-signed-value-of-the-64-fitted-operand-bits svex-eval svexlist-eval
           svex-apply 4vec-? 3vec-?) (m5d-vg-test)) :do-not-induct t))))
(defthmd s14-fetch-selected-physical-bank-is-the-upper-four-weight-address-bits-or-the-exp-endpoint
 (let* ((family (s14-effect-fetch-bank-family pc age)) (fields (s14-snapshot-board-fields env))
        (weight (nth 19 fields)) (arg (nth 20 fields)))
  (implies (and (implies (eq family :weights) (integerp weight)) (implies (eq family :exp) (integerp arg)))
   (equal (s14-fetch-bank-at-board-cut pc age env)
      (case family (:weights (loghead 4 (logtail 14 weight))) (:exp (if (< (logext 64 arg) 4096) 0 1)) (otherwise 0)))))
 :hints (("Goal" :use ((:instance s14-bank-expression-nth-of-the-board-ordered-fields (i 19) (terms (s14-snapshot-field-equations)))
                       (:instance s14-bank-expression-nth-of-the-board-ordered-fields (i 20) (terms (s14-snapshot-field-equations))))
    :in-theory (union-theories '(s14-fetch-bank-at-board-cut s14-effect-fetch-bank-index s14-snapshot-board-fields
           s14-bank-upper-four-measured-weight-bits s14-bank-coded-exp-comparison
           (:e len) (:e s14-snapshot-field-equations) (:e natp) (:e <) s14-event-routed-eval-int (:e integerp))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
