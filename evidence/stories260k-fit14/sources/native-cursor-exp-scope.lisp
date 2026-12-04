(in-package "SV")
(include-book "native-cursor-reduced-masks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-cursor-status-other-than-exp (rows)
  (if (endp rows) nil
    (b* ((name (svar->name (caar rows)))
         ((when (or (s14-cursor-path-contains "exponential" name)
                    (member-equal name '(("core" . "exp_range") ("core" . "exp_valid")
                                         ("core" . "endpoint_select_q")))))
          (s14-cursor-status-other-than-exp (cdr rows))))
      (cons (car rows) (s14-cursor-status-other-than-exp (cdr rows))))))

(defund s14-cursor-exposes-an-exp-status-at-this-clock ()
  (m5d-vg-all
    (list (m5d-vg-test '=== (car (m5d-vg-decoder)) 2)
          (m5d-vg-test '=== (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 2))))

(defconst *s14-native-cursor-non-exp-mask*
  (s14-cursor-status-other-than-exp *s14-native-cursor-small-mask*))

(defund s14-native-non-exp-cursor-mask-known (env)
  (svex-env-boolmasks-ok env *s14-native-cursor-non-exp-mask*))

(defund s14-native-age-scoped-cursor-mask-known (env)
  (or (s14-native-cursor-small-mask-known env)
      (and (s14-native-non-exp-cursor-mask-known env)
           (equal (svex-eval (s14-cursor-exposes-an-exp-status-at-this-clock) env) 0))))

(defund s14-non-exp-cursor-selected-word (i)
  (let ((guard
          (m5d-vg-all (list (m5d-vg-test '=== (m5d-vg-running) 1)
                 (m5d-vg-test '=== (s14-cursor-exposes-an-exp-status-at-this-clock) 0)))))
    (svex-call '? (list guard (s14-reduced-cursor-native-word i)
                            (s14-reduced-cursor-source-word i)))))

(local
 (defthmd s14-running-non-exp-guard-selects-the-fitted-word
   (implies (and (equal (svex-eval run env) 1) (equal (svex-eval exp-cycle env) 0))
     (equal (svex-eval (svex-call '? (list (m5d-vg-all (list (m5d-vg-test '=== run 1)
                                                           (m5d-vg-test '=== exp-cycle 0)))
                                        native source)) env)
            (svex-eval native env)))
   :hints (("Goal" :in-theory (enable m5d-vg-all m5d-vg-test s14-public-limit-term
              svex-eval svexlist-eval svex-apply 4vec-? 3vec-? 4vec-=== 4vec-equiv
              4vec-bitand 4vec-concat bool->vec)))))

(local
 (defthmd s14-scope-selects-the-fitted-word
   (implies (and (equal (svex-eval (m5d-vg-running) env) 1)
                 (equal (svex-eval (s14-cursor-exposes-an-exp-status-at-this-clock) env) 0))
     (equal (svex-eval (s14-non-exp-cursor-selected-word i) env)
            (svex-eval (s14-reduced-cursor-native-word i) env)))
   :hints (("Goal" :in-theory (union-theories '(s14-non-exp-cursor-selected-word
            s14-running-non-exp-guard-selects-the-fitted-word) (theory 'minimal-theory))
       :do-not-induct t))))

(defun s14-non-exp-scope-word-proof (i name)
  (declare (xargs :mode :program))
  (b* ((lhs (s14-non-exp-cursor-selected-word i))
       (rhs (s14-reduced-cursor-source-word i))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs)
                                      *s14-native-cursor-non-exp-mask*)))
    `(defthmd ,name
       (implies (and (equal (svex-eval (m5d-vg-running) env) 1)
                     (s14-native-age-scoped-cursor-mask-known env))
         (equal (svex-eval (s14-reduced-cursor-native-word ,i) env)
                (svex-eval (s14-reduced-cursor-source-word ,i) env)))
       :hints (("Goal"
          :use ((:instance s14-scope-selects-the-fitted-word (i ,i))
                (:instance s14-public-verified-outputs-agree
                  (lhs (s14-non-exp-cursor-selected-word ,i))
                  (rhs (s14-reduced-cursor-source-word ,i))
                  (masks *s14-native-cursor-non-exp-mask*) (proof ',proof))
                ,(nth i '(s14-reduced-running-cursor-busy s14-reduced-running-cursor-fault
                          s14-reduced-running-cursor-pc s14-reduced-running-cursor-age
                          s14-reduced-running-cursor-i s14-reduced-running-cursor-j
                          s14-reduced-running-cursor-k s14-reduced-running-cursor-layer
                          s14-reduced-running-cursor-position s14-reduced-running-cursor-limit)))
          :in-theory (union-theories '(s14-native-non-exp-cursor-mask-known
                   s14-native-age-scoped-cursor-mask-known
                   (:e s14-non-exp-cursor-selected-word) (:e s14-reduced-cursor-source-word)
                   (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                   (:e svar-boolmasks-p)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-non-exp-scope-word-proof 0 's14-scoped-native-cursor-busy)))
(make-event (value (s14-non-exp-scope-word-proof 1 's14-scoped-native-cursor-fault)))
(make-event (value (s14-non-exp-scope-word-proof 2 's14-scoped-native-cursor-pc)))
(make-event (value (s14-non-exp-scope-word-proof 3 's14-scoped-native-cursor-age)))
(make-event (value (s14-non-exp-scope-word-proof 4 's14-scoped-native-cursor-i)))
(make-event (value (s14-non-exp-scope-word-proof 5 's14-scoped-native-cursor-j)))
(make-event (value (s14-non-exp-scope-word-proof 6 's14-scoped-native-cursor-k)))
(make-event (value (s14-non-exp-scope-word-proof 7 's14-scoped-native-cursor-layer)))
(make-event (value (s14-non-exp-scope-word-proof 8 's14-scoped-native-cursor-position)))
(make-event (value (s14-non-exp-scope-word-proof 9 's14-scoped-native-cursor-limit)))
