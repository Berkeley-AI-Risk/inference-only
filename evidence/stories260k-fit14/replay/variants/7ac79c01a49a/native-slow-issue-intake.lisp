(in-package "SV")

(include-book "native-slow-issue-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-iterative-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local (defthmd s14-slow-issue-intake-roles-name-the-original-operations
  (implies (member-equal pc (append *s14-root-sites* *s14-div-sites*))
           (and (natp pc) (< pc 104)
                (equal (car (nth pc *s14-native-observer-roles*))
                       (if (s14-iterative-root-site-p pc) :isqrt :div))
                (equal (car (nth pc *s14-pc-insns*))
                       (if (s14-iterative-root-site-p pc) :isqrt :div))))
  :hints (("Goal" :in-theory
           (union-theories '(s14-iterative-root-site-p member-equal (:e nth) (:e natp) (:e <)
                             (:e binary-append) (:e equal) (:e endp) (:e car) car-cons cdr-cons)
                           (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s14-slow-issue-selected-expressions-encode-the-intake-fields
  (let* ((payload (s14-fast-age-two-payload env))
         (values (s14-fast-role-values (cadr (nth pc *s14-native-observer-roles*)) payload)))
    (implies (member-equal pc (append *s14-root-sites* *s14-div-sites*))
             (and (equal (svex-eval (s14-fitted-selected-source-expression pc 9) env)
                         (loghead 64 (nth 0 values)))
                  (implies (member-equal pc *s14-div-sites*)
                           (equal (svex-eval (s14-fitted-selected-source-expression pc 10) env)
                                  (loghead 64 (nth 1 values)))))))
  :hints (("Goal"
           :use (s14-slow-issue-intake-roles-name-the-original-operations
                 (:instance s14-fast-age-two-payload-has-the-declared-width)
                 (:instance s14-every-physical-issue-payload-refines-the-routed-operands
                            (payload (s14-fast-age-two-payload env)))
                 (:instance s14-fitted-source-expressions-evaluate-the-routed-data (group 9))
                 (:instance s14-fitted-source-expressions-evaluate-the-routed-data (group 10)))
           :in-theory (union-theories '(s14-native-site-payload-refines s14-physical-issued-payload-ok
                                       s14-physical-issue-source-domain s14-probe-arity
                                       s14-iterative-root-site-p
                                       (:e <) (:e equal) (:e member-eq) (:e len) (:e nth)
                                       (:e natp) (:e car) (:e cdr)
                                       member-equal (:e binary-append) (:e endp)
                                       car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s14-slow-issue-first-two-positions
  (and (equal (nth 0 xs) (car xs)) (equal (nth 1 xs) (cadr xs)))
  :hints (("Goal" :expand ((nth 1 xs) (nth 0 xs) (nth 0 (cdr xs)))))))

(local (defthmd s14-slow-issue-intake-projects-the-first-two-argument-values
  (implies (equal fields (s14-intake-argument-values args))
           (and (equal (loghead 64 (nth 0 fields)) (loghead 64 (cadar args)))
                (equal (loghead 64 (nth 1 fields)) (loghead 64 (cadadr args)))))
  :hints (("Goal"
           :use ((:instance s14-intake-argument-value-at-position (n 0))
                 (:instance s14-intake-argument-value-at-position (n 1))
                 (:instance s14-slow-issue-first-two-positions (xs args)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthmd s14-slow-issue-age-two-native-source-words-encode-the-literal-transaction
  (let* ((ram (acl2::tp-get :ram ref))
         (tape (acl2::tp-get :tape ref))
         (issue (s14-intake-age-two-state entry rx0 rx1))
         (env (s14-public-native-base 1 rx2 issue))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (svex-eval (s14-iterative-request-denominator) env))
         (args (cadr (acl2::tp-get :txn ref))))
    (implies (and (booleanp rootp) (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                  (s14-slow-issue-cursor-aligned-p pc i j k ell pos limit rom ref)
                  (s14-intake-transaction-prefix-p entry rx0 rx1 rx2 pc i j k ell pos limit ram rom tape)
                  (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1))
      (and (equal x (loghead 64 (cadar args)))
           (implies (not rootp) (equal d (loghead 64 (cadadr args)))))))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use (s14-slow-issue-age-two-intake-uses-the-literal-tp-get-transaction
          (:instance s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
           (prior entry) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-slow-issue-intake-projects-the-first-two-argument-values
           (fields (s14-fast-role-values (cadr (nth pc *s14-native-observer-roles*))
                      (s14-fast-age-two-payload
                       (s14-public-native-base 1 rx2 (s14-intake-age-two-state entry rx0 rx1)))))
           (args (cadr (acl2::tp-get :txn ref))))
          (:instance s14-slow-issue-selected-expressions-encode-the-intake-fields
           (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state entry rx0 rx1))))
          (:instance s14-intake-fitted-iterative-request-selects-its-age-two-source
           (numeratorp t) (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state entry rx0 rx1))))
          (:instance s14-intake-fitted-iterative-request-selects-its-age-two-source
           (numeratorp nil) (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state entry rx0 rx1)))))
    :in-theory (union-theories '(booleanp s14-iterative-request-numerator s14-iterative-request-denominator
          s14-intake-iterative-port member-equal (:e member-equal) (:e binary-append)
          (:e equal) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
