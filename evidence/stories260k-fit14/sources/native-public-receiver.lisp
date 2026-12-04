(in-package "SV")
(include-book "native-public-rx" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-public-read-fields (fields registers)
 (if (endp fields) nil
  (cons (svex-eval (s14-public-previous-term (car fields)) registers)
        (s14-public-read-fields (cdr fields) registers))))
(defun s14-public-source-fields (rows)
 (if (endp rows) nil
  (cons (list (caar rows) (caddar rows)) (s14-public-source-fields (cdr rows)))))
(defthmd s14-public-rtl-prior-evaluation
 (equal (svex-alist-eval (s14-public-rtl-prior-fields fields) env)
        (s14-field-env (s14-public-source-fields fields) (s14-public-read-fields fields env)))
 :hints (("Goal" :induct (s14-public-read-fields fields env)
          :in-theory (e/d (s14-public-rtl-prior-fields s14-public-source-fields
                   s14-public-read-fields s14-field-env s14-old-pin svex-alist-eval s14-public-register-key)
                         (svex-eval s14-public-previous-term)))))
(local (defthmd s14-lookup-of-plain-public-inputs
 (implies (and (bitp rst) (bitp rx))
  (and (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst)
       (equal (svex-env-lookup "uart_rx_d" (s14-public-base-env rst rx params prior)) rx)))
 :hints (("Goal" :in-theory (enable s14-public-base-env svex-env-lookup acl2::bitp 4vec-fix 4vec-p)))))
(local (defthmd s14-lookup-known-public-pins
 (implies (and (bitp rst) (bitp rx))
  (and (equal (svex-env-lookup "service_rst_n" (s14-public-native-base rst rx prior)) rst)
       (equal (svex-env-lookup "uart_rx_d" (s14-public-native-base rst rx prior)) rx)))
 :hints (("Goal" :use ((:instance s14-lookup-of-plain-public-inputs (params (cadddr (s14-machine-tables)))))
       :in-theory (union-theories '(s14-public-native-base) (theory 'minimal-theory))))))
(local (defthmd s14-public-concrete-rx-substitution
 (equal (svex-alist-eval (s14-public-rx-subst) env)
  (let ((rst (svex-env-lookup "service_rst_n" env)) (pin (svex-env-lookup "uart_rx_d" env)))
   (append (list (cons "clk" 1) (s14-old-pin "clk" 0)
                          (cons "rst_n" rst) (s14-old-pin "rst_n" rst)
                          (s14-old-pin "serial_i" pin))
           (s14-field-env *s14-rx-fields* (s14-public-read-fields *s14-public-rx-fields* env)))))
 :hints (("Goal" :in-theory (e/d (s14-public-rx-subst s14-public-rtl-prior-evaluation s14-old-pin s14-field-env s14-public-read-fields
                 s14-public-previous-term s14-public-limit-term s14-public-register-key
                 svex-alist-eval svex-eval) (s14-public-rtl-prior-fields
                 s14-public-source-fields svex-env-lookup))
       :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-public-eval-source-word
 (implies (and (natp i) (< i (len terms)))
  (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(defthmd s14-public-reference-field-value
 (implies (and (bitp rst) (bitp rx) (natp i) (< i 8))
  (b* ((base (s14-public-native-base rst rx prior)))
   (equal (svex-eval (s14-public-rx-expected-term i) base)
     (nth i (s14-rx-next (s14-public-read-fields *s14-public-rx-fields* base) rx rst)))))
 :hints (("Goal" :in-theory (union-theories '(s14-public-rx-expected-term s14-rx-next
        s14-public-concrete-rx-substitution s14-lookup-known-public-pins
        svex-rewrite-top-correct svex-eval-of-svex-subst s14-public-eval-source-word (:e len))
        (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-public-limited-projection
 (implies (member-equal width '(1 2 3 8))
  (equal (svex-eval (s14-public-limit-term width rhs) env)
         (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd s14-public-var-projection
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(defthmd s14-public-real-raised-field-value
 (implies (and (bitp rst) (bitp rx) (member-equal (caddr row) '(1 2 3 8)))
  (equal (svex-eval (s14-public-previous-term row) (s14-public-native-high prior rst rx))
         (svex-eval (s14-public-risen-term row) (s14-public-native-base rst rx prior))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name (cadr row))))
       :in-theory (union-theories '(s14-public-previous-term s14-public-risen-term
                     s14-public-limited-projection s14-public-var-projection)
                     (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))
(defund s14-fitted-receiver-view (registers)
 (s14-public-read-fields *s14-public-rx-fields* registers))
(defund s14-fitted-receiver-known (prior rst rx)
 (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) *s14-receiver-state-masks*))
; Restrict input types only for the two sampled pins and the old RX register bits.
; The issuing edge always uses the real flattened low and high clock transitions.
(local (defthmd s14-public-eight-source-rx-results
 (equal (list (nth 0 (s14-rx-next old pin rst)) (nth 1 (s14-rx-next old pin rst)) (nth 2 (s14-rx-next old pin rst)) (nth 3 (s14-rx-next old pin rst)) (nth 4 (s14-rx-next old pin rst)) (nth 5 (s14-rx-next old pin rst)) (nth 6 (s14-rx-next old pin rst)) (nth 7 (s14-rx-next old pin rst))) (s14-rx-next old pin rst))
 :hints (("Goal" :in-theory (union-theories '(s14-rx-next svexlist-eval nth car-cons cdr-cons (:e car) (:e cdr) (:e zp) (:e nth) (:e svex-kind) (:e binary-+)) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-fitted-receiver-matches-every-source-field-on-one-clock
 (implies (and (bitp rst) (bitp rx) (s14-fitted-receiver-known prior rst rx))
  (equal (s14-fitted-receiver-view (s14-public-native-high prior rst rx))
         (s14-rx-next (s14-fitted-receiver-view (s14-public-native-base rst rx prior)) rx rst)))
 :hints (("Goal" :use ((:instance s14-public-eight-source-rx-results
 (old (s14-fitted-receiver-view (s14-public-native-base rst rx prior))) (pin rx))
    (:instance s14-fitted-rx-state-transition (env (s14-public-native-base rst rx prior)))
    (:instance s14-public-reference-field-value (i 0))
    (:instance s14-public-real-raised-field-value (row (nth 0 *s14-public-rx-fields*)))
    (:instance s14-fitted-rx-counter-transition (env (s14-public-native-base rst rx prior)))
    (:instance s14-public-reference-field-value (i 1))
    (:instance s14-public-real-raised-field-value (row (nth 1 *s14-public-rx-fields*)))
    (:instance s14-fitted-rx-bit-transition (env (s14-public-native-base rst rx prior)))
    (:instance s14-public-reference-field-value (i 2))
    (:instance s14-public-real-raised-field-value (row (nth 2 *s14-public-rx-fields*)))
    (:instance s14-fitted-rx-shift-transition (env (s14-public-native-base rst rx prior)))
    (:instance s14-public-reference-field-value (i 3))
    (:instance s14-public-real-raised-field-value (row (nth 3 *s14-public-rx-fields*)))
    (:instance s14-fitted-rx-meta-transition (env (s14-public-native-base rst rx prior)))
    (:instance s14-public-reference-field-value (i 4))
    (:instance s14-public-real-raised-field-value (row (nth 4 *s14-public-rx-fields*)))
    (:instance s14-fitted-rx-sync-transition (env (s14-public-native-base rst rx prior)))
    (:instance s14-public-reference-field-value (i 5))
    (:instance s14-public-real-raised-field-value (row (nth 5 *s14-public-rx-fields*)))
    (:instance s14-fitted-rx-valid-transition (env (s14-public-native-base rst rx prior)))
    (:instance s14-public-reference-field-value (i 6))
    (:instance s14-public-real-raised-field-value (row (nth 6 *s14-public-rx-fields*)))
    (:instance s14-fitted-rx-byte-transition (env (s14-public-native-base rst rx prior)))
    (:instance s14-public-reference-field-value (i 7))
    (:instance s14-public-real-raised-field-value (row (nth 7 *s14-public-rx-fields*)))
  )
  :in-theory (union-theories '(s14-fitted-receiver-view s14-fitted-receiver-known
               s14-public-read-fields (:e nth) car-cons cdr-cons (:e car) (:e cdr) (:e natp) (:e member-equal))
              (theory 'minimal-theory)) :do-not-induct t)))
