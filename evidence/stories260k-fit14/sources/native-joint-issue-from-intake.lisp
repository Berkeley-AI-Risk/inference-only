; The checked FETCH arguments supply the selected ready tests at the real ISSUE.
(in-package "SV")

(include-book "native-intake-transaction-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-ordinary-intake-selects-the-known-q-field
   (implies (s14-intake-ordinarily-signed-role-p (s14-role-name role))
     (equal (s14-fast-source-ready role)
            (s14-arithmetic-known-word
               (s14-arithmetic-source-word (s14-intake-ordinary-field (s14-role-name role))))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fast-source-ready s14-intake-ordinary-field
          s14-intake-ordinarily-signed-role-p member-equal assoc-equal
          (:e equal) (:e member-equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-intake-has-a-binary-captured-word
   (implies (s14-intake-ordinary-argument-p bank phase entry r0 r1 value)
     (integerp (s14-intake-read-response bank (s14-intake-age-two-state entry r0 r1))))
   :hints (("Goal"
     :use ((:instance s14-intake-either-real-fetch-retains-the-selected-response-at-issue
             (prior entry) (rx0 r0) (rx1 r1)
             (source (loghead (s14-ordinary-source-width bank) value))))
     :in-theory (union-theories '(s14-intake-ordinary-argument-p (:type-prescription acl2::loghead-type))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-exact-intake-argument-supplies-its-selected-live-ready-test
  (let ((env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
    (implies (s14-intake-argument-p role argument reads0 reads1 prior rx0 rx1 rx2)
      (equal (svex-eval (s14-fast-source-ready role) env) 1)))
  :hints (("Goal"
    :cases ((s14-intake-ordinarily-signed-role-p (s14-role-name role)))
    :use (s14-ordinary-intake-selects-the-known-q-field
          (:instance s14-intake-arithmetic-source-reads-the-ordinary-response-register
            (bank (s14-role-name role)) (rx rx2) (prior (s14-intake-age-two-state prior rx0 rx1)))
          (:instance s14-ordinary-intake-has-a-binary-captured-word
            (bank (s14-role-name role)) (entry prior) (r0 rx0) (r1 rx1) (value (cadr argument))
            (phase (if (assoc-eq (s14-role-name role) reads0) 0 1)))
          (:instance s14-arithmetic-eval-known-word
            (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1)))
            (term (s14-arithmetic-source-word (s14-intake-ordinary-field (s14-role-name role))))))
    :in-theory (union-theories '(s14-intake-argument-p s14-intake-special-source-p
          s14-intake-ordinarily-signed-role-p s14-role-name s14-fast-source-ready
          (:e member-equal) (:e assoc-equal) (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-exact-intake-arguments-supply-all-selected-live-ready-tests
  (implies (s14-intake-arguments-p roles args reads0 reads1 prior rx0 rx1 rx2)
    (s14-reached-arithmetic-tests-pass-p (s14-fast-ready-terms roles)
       (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
  :hints (("Goal"
    :induct (s14-intake-arguments-p roles args reads0 reads1 prior rx0 rx1 rx2)
    :in-theory (union-theories '(s14-intake-arguments-p s14-fast-ready-terms
          s14-reached-arithmetic-tests-pass-p endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-exact-intake-argument-supplies-its-selected-live-ready-test
            (role (car roles)) (argument (car args)))))))

(defthmd s14-literal-two-fetch-intake-supplies-the-base-issue-data-guard
  (implies (and (natp pc) (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape))
    (equal (svex-eval (s14-fast-live-data-guard pc)
                     (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))) 1))
  :hints (("Goal"
    :use (s14-intake-legal-released-prefix-reaches-the-actual-issue-view
          (:instance s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock
            (prior (s14-intake-age-two-state prior rx0 rx1)) (age 2) (rx rx2))
          (:instance s14-exact-intake-arguments-supply-all-selected-live-ready-tests
            (roles (cadr (nth pc *s14-native-observer-roles*)))
            (args (cadr (acl2::tp-transaction (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))
                           ram rom tape)))
            (reads0 (s14-intake-ordered-rows pc prior rx0))
            (reads1 (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1))))
    :in-theory (union-theories '(s14-intake-transaction-prefix-p s14-fast-live-data-guard
           s14-reached-arithmetic-successful-tests-enable-the-guard
           s14-reached-arithmetic-tests-pass-p (:e natp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
