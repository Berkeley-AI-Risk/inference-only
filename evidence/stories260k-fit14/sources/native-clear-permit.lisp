(in-package "SV")
(include-book "native-public-parser" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defund s14-native-clear-permit-before ()
  (svex-rewrite-top
    (svex-compose (svex-lookup "chip/service/n216_7" (cadr (s14-machine-tables)))
                  '(("core_clk" . 0)))))

(defund s14-source-clear-permit-before ()
  (let ((sources (s14-public-parser-sources)))
    (with-fast-alist sources
      (svex-rewrite-top
        (s14-public-limit-term 1 (svex-call 'bitnot (list (svex-subst *s14-clear-eq* sources))))))))

(local (defthm s14-clear-permit-is-a-real-observed-contact
  (svex-lookup "chip/service/n216_7" (cadr (s14-machine-tables)))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (union-theories '((:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr))
                                             (theory 'minimal-theory))))))

(defthmd s14-clear-permit-form-reads-the-actual-pre-edge-contact
  (equal (svex-env-lookup "chip/service/n216_7"
                        (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
         (svex-eval (s14-native-clear-permit-before) (s14-public-native-base rst rx prior)))
  :hints (("Goal" :in-theory (union-theories '(s14-native-clear-permit-before
                       s14-public-native-base s14-public-base-env
                       svex-rewrite-top-correct svex-eval-of-svex-compose s14-native-half-clock
                       svex-env-lookup-of-svex-alist-eval s14-clear-permit-is-a-real-observed-contact
                       svex-alist-eval svex-eval-of-quoted (:e svar-p) (:e svex-kind) (:e svex-quote->val) binary-append
                       car-cons cdr-cons mv-nth (:e mv-nth) (:e zp))
                      (theory 'minimal-theory)) :do-not-induct t)))

(make-event
  (b* ((hardware (s14-native-clear-permit-before)) (source (s14-source-clear-permit-before))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference hardware source)
                                             *s14-public-parser-masks*)))
    (value `(defthmd s14-fitted-clear-permit-agrees-with-source-parser
      (implies (svex-env-boolmasks-ok env *s14-public-parser-masks*)
        (equal (svex-eval (s14-native-clear-permit-before) env)
               (svex-eval (s14-source-clear-permit-before) env)))
      :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                  (lhs (s14-native-clear-permit-before)) (rhs (s14-source-clear-permit-before))
                  (masks *s14-public-parser-masks*) (proof ',proof)))
                        :in-theory (union-theories '((:e s14-native-clear-permit-before)
                         (:e s14-source-clear-permit-before) (:e s14-snapshot-verified-proof)
                         (:e s14-public-bit-difference) (:e svar-boolmasks-p))
                        (theory 'minimal-theory)) :do-not-induct t))))))

(defthmd s14-actual-native-permit-follows-the-source-clear-parser
  (implies (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) *s14-public-parser-masks*)
     (equal (svex-env-lookup "chip/service/n216_7"
                          (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
            (svex-eval (s14-source-clear-permit-before) (s14-public-native-base rst rx prior))))
  :hints (("Goal" :use (s14-clear-permit-form-reads-the-actual-pre-edge-contact
                       (:instance s14-fitted-clear-permit-agrees-with-source-parser
                         (env (s14-public-native-base rst rx prior))))
                  :in-theory (theory 'minimal-theory) :do-not-induct t)))
