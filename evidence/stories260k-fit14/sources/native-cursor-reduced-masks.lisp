(in-package "SV")
(include-book "native-cursor-observed" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-known-cells" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-cursor-path-contains (part path)
  (if (atom path) (equal path part)
    (or (equal (car path) part) (s14-cursor-path-contains part (cdr path)))))

(defun s14-cursor-demand-without-exp-data (asks)
  (if (endp asks) nil
    (if (s14-cursor-path-contains "bp_reg_sync" (svar->name (caar asks)))
      (s14-cursor-demand-without-exp-data (cdr asks))
      (cons (car asks) (s14-cursor-demand-without-exp-data (cdr asks))))))

(defun s14-cursor-merge-mask-lists (asks acc)
  (if (endp asks) acc
    (let* ((key (caar asks))
           (mask (logior (cdar asks) (ifix (cdr (assoc-equal key acc))))))
      (s14-cursor-merge-mask-lists (cdr asks)
        (acons key mask (remove-assoc-equal key acc))))))

(defconst *s14-native-cursor-small-mask*
  (s14-cursor-merge-mask-lists
    (s14-cursor-demand-without-exp-data
      (append (m5d-vg-mask 0) (m5d-vg-mask 1) (m5d-vg-mask 2) (m5d-vg-mask 3)))
    *s14-native-public-known-input-masks*))

(defund s14-native-cursor-small-mask-known (env)
  (svex-env-boolmasks-ok env *s14-native-cursor-small-mask*))

(defund s14-reduced-cursor-source-word (i)
  (nth i (m5d-vg-source-terms)))

(defund s14-reduced-cursor-native-word (i)
  (nth i (m5d-vg-fitted-terms *m5d-vg-cursor-fields*)))

(defund s14-reduced-cursor-guarded-word (i)
  (svex-call '? (list (m5d-vg-test '=== (m5d-vg-running) 1)
       (s14-reduced-cursor-native-word i) (s14-reduced-cursor-source-word i))))

(local
 (defthmd s14-exact-case-comparison-selects-the-right-cursor-word
   (implies (equal (svex-eval guard env) 1)
     (equal (svex-eval (svex-call '? (list (m5d-vg-test '=== guard 1) native source)) env)
            (svex-eval native env)))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term
             svex-eval svexlist-eval svex-apply 4vec-? 3vec-? 4vec-=== 4vec-equiv
             4vec-concat bool->vec)))))

(local
 (defthmd s14-true-running-condition-keeps-the-native-word
   (implies (equal (svex-eval (m5d-vg-running) env) 1)
     (equal (svex-eval (s14-reduced-cursor-guarded-word i) env)
            (svex-eval (s14-reduced-cursor-native-word i) env)))
   :hints (("Goal" :in-theory (union-theories '(s14-reduced-cursor-guarded-word
         s14-exact-case-comparison-selects-the-right-cursor-word) (theory 'minimal-theory))
      :do-not-induct t))))

(defun s14-reduced-cursor-certificate (i name)
  (declare (xargs :mode :program))
  (b* ((actual (s14-reduced-cursor-guarded-word i))
       (expected (s14-reduced-cursor-source-word i))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference actual expected)
                                          *s14-native-cursor-small-mask*)))
    `(defthmd ,name
       (implies (and (equal (svex-eval (m5d-vg-running) env) 1)
                     (s14-native-cursor-small-mask-known env))
         (equal (svex-eval (s14-reduced-cursor-native-word ,i) env)
                (svex-eval (s14-reduced-cursor-source-word ,i) env)))
       :hints (("Goal"
         :use ((:instance s14-true-running-condition-keeps-the-native-word (i ,i))
               (:instance s14-public-verified-outputs-agree
                  (lhs (s14-reduced-cursor-guarded-word ,i))
                  (rhs (s14-reduced-cursor-source-word ,i))
                  (masks *s14-native-cursor-small-mask*) (proof ',proof)))
         :in-theory (union-theories '(s14-native-cursor-small-mask-known
                  (:e s14-reduced-cursor-guarded-word) (:e s14-reduced-cursor-source-word)
                  (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                  (:e svar-boolmasks-p)) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-reduced-cursor-certificate 0 's14-reduced-running-cursor-busy)))
(make-event (value (s14-reduced-cursor-certificate 1 's14-reduced-running-cursor-fault)))
(make-event (value (s14-reduced-cursor-certificate 2 's14-reduced-running-cursor-pc)))
(make-event (value (s14-reduced-cursor-certificate 3 's14-reduced-running-cursor-age)))
(make-event (value (s14-reduced-cursor-certificate 4 's14-reduced-running-cursor-i)))
(make-event (value (s14-reduced-cursor-certificate 5 's14-reduced-running-cursor-j)))
(make-event (value (s14-reduced-cursor-certificate 6 's14-reduced-running-cursor-k)))
(make-event (value (s14-reduced-cursor-certificate 7 's14-reduced-running-cursor-layer)))
(make-event (value (s14-reduced-cursor-certificate 8 's14-reduced-running-cursor-position)))
(make-event (value (s14-reduced-cursor-certificate 9 's14-reduced-running-cursor-limit)))
