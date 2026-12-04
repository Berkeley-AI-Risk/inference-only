; Establish the actual tested ISSUE guard at age two.
(in-package "SV")

(include-book "native-joint-issue-from-intake" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-issue-ready-terms" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-issue-ordered-intake" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-v2-ordered-age-two-intake-supplies-the-physical-ready-tests
  (let* ((prior (s14-intake-age-two-state entry r0 r1))
         (env (s14-public-native-base 1 rx prior)))
    (implies (and (natp pc)
                  (s14-issue-ordered-fetch-intake-p entry r0 r1 rx pc i j k ell pos limit ghost rom ref))
      (and (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)
           (s14-reached-arithmetic-tests-pass-p
             (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env))))
  :hints (("Goal"
    :use ((:instance s14-literal-two-fetch-intake-supplies-the-base-issue-data-guard
             (prior entry) (rx0 r0) (rx1 r1) (rx2 rx)
             (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-the-fitted-fast-issue-guard-supplies-all-of-its-selected-tests
             (env (s14-public-native-base 1 rx (s14-intake-age-two-state entry r0 r1)))))
    :in-theory (union-theories '(s14-issue-ordered-fetch-intake-p (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
