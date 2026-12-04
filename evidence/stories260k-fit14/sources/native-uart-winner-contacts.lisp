(in-package "SV")
(include-book "native-uart-done-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "observer-lanes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-uart-nine-fitted-winner-contacts ()
  (m5d-vg-pack (reverse (cadr (assoc-eq :winner acl2::*s14-native-event-control*)))))

(defund s14-uart-winner-metadata-expression ()
  (svex-lookup "winner" (s14-physical-reply-metadata-sources)))

(local
 (defthmd s14-winner-contact-agreement-uses-four-valued-registers
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup
                                     4vec-boolmaskp)))))

(local
 (defthmd s14-physical-winner-projection-is-the-metadata-word
   (equal (svex-eval (s14-uart-winner-metadata-expression) env)
          (svex-env-lookup "winner" (s14-fitted-metadata-env env)))
   :hints (("Goal"
      :in-theory (union-theories '(s14-uart-winner-metadata-expression s14-fitted-metadata-env
                     svex-env-lookup-of-svex-alist-eval
                     (:e s14-physical-reply-metadata-sources) (:e svex-lookup))
                  (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(make-event
 (b* ((left (s14-uart-nine-fitted-winner-contacts))
      (right (s14-uart-winner-metadata-expression))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference left right) nil)))
   (value
     `(defthmd s14-physical-uart-winner-is-the-nine-fitted-preedge-contacts
        (equal (svex-eval (s14-uart-nine-fitted-winner-contacts) env)
               (svex-env-lookup "winner" (s14-fitted-metadata-env env)))
        :hints (("Goal"
          :use (s14-physical-winner-projection-is-the-metadata-word
                (:instance s14-public-verified-outputs-agree
                  (lhs (s14-uart-nine-fitted-winner-contacts))
                  (rhs (s14-uart-winner-metadata-expression)) (masks nil) (proof ',proof)))
          :in-theory (union-theories '(s14-winner-contact-agreement-uses-four-valued-registers
                   (:e s14-uart-nine-fitted-winner-contacts) (:e s14-uart-winner-metadata-expression)
                   (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                   (:e svar-boolmasks-p))
                (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))
