(in-package "SV")
(include-book "native-engine-argument-view" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-scoped-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-preedge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-iterative-argument-test-compares-the-two-values
  (equal (svex-eval (m5d-vg-test '=== a b) env)
         (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
  :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                                    svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-iterative-clock-code-matches-only-its-own-operation
  (and (iff (equal (s14-op-code op *s14-operation-order*) 9) (equal op :div))
       (iff (equal (s14-op-code op *s14-operation-order*) 11) (equal op :isqrt)))
  :hints (("Goal" :in-theory (enable s14-op-code) :do-not-induct t))))

(local
 (defthmd s14-iterative-argument-conjunction-combines-three-tests
  (equal (svex-eval (m5d-vg-all (list (m5d-vg-test '=== a b)
                                     (m5d-vg-test '=== c d)
                                     (m5d-vg-test '=== x y))) env)
         (if (and (equal (svex-eval a env) (svex-eval b env))
                  (equal (svex-eval c env) (svex-eval d env))
                  (equal (svex-eval x env) (svex-eval y env)))
             1 0))
  :hints (("Goal" :in-theory (e/d (m5d-vg-all svexlist-eval svex-eval-of-svex-call
                     svex-apply 4vec-bitand s14-iterative-argument-test-compares-the-two-values)
                    (m5d-vg-test)) :do-not-induct t))))

(defund s14-iterative-current-live-term (rootp)
 (let ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
   (m5d-vg-all (list (m5d-vg-test '=== (car old) 1) (m5d-vg-test '=== (cadr old) 0)
                    (m5d-vg-test '=== (car (m5d-vg-decoder)) (if rootp 11 9))))))

(local
 (defthmd s14-first-two-native-cursor-fields-by-index
   (and (equal (nth 0 x) (car x)) (equal (nth 1 x) (cadr x)))
   :hints (("Goal" :in-theory (enable nth)))))

(defthmd s14-current-busy-fault-and-age-terms-read-the-delay-registers
  (let ((base (s14-public-native-base rst rx prior))
        (old (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
        (view (m5d-vg-cursor-view prior)))
    (and (equal (svex-eval (car old) base) (car view))
         (equal (svex-eval (cadr old) base) (cadr view))
         (equal (svex-eval (nth 3 old) base) (nth 3 view))))
  :hints (("Goal"
    :use (s14-native-prior-cursor-terms-read-the-actual-ten-cursor-fields
        (:instance s14-native-engine-individual-delayed-argument (n 0)
          (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
          (env (s14-public-native-base rst rx prior)))
        (:instance s14-native-engine-individual-delayed-argument (n 1)
          (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
          (env (s14-public-native-base rst rx prior)))
        (:instance s14-native-engine-individual-delayed-argument (n 3)
          (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
          (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '((:e m5d-vg-prior-terms) (:e len) (:e <) (:e natp)
                s14-first-two-native-cursor-fields-by-index (:e car) (:e cdr) (:e nth) (:e consp))
               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-actual-selected-iterative-request-uses-the-current-original-cursor
  (let ((view (m5d-vg-cursor-view prior)))
    (implies (and (equal (nth 1 view) 0)
                  (implies (equal (car view) 1)
                    (acl2::m5d-hardware-coordinate-p (nth 2 view) (nth 7 view) (nth 8 view) (nth 9 view))))
      (equal (svex-eval (s14-iterative-current-live-term rootp) (s14-public-native-base rst rx prior))
             (if (acl2::m5d-slow-engine-selected (if rootp :isqrt :div) view) 1 0))))
  :hints (("Goal"
    :use (s14-current-busy-fault-and-age-terms-read-the-delay-registers
          s14-actual-active-op-decode-selects-the-original-m1-source-operation)
    :in-theory (union-theories '(s14-iterative-current-live-term acl2::m5d-slow-engine-selected
               s14-iterative-clock-code-matches-only-its-own-operation
               s14-iterative-argument-conjunction-combines-three-tests
               svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) s14-first-two-native-cursor-fields-by-index
               (:e len) (:e <) (:e natp) (:e consp) (:e endp) (:e nth) (:e car) (:e cdr)
               car-cons cdr-cons)
           (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
