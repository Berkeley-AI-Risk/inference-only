; Share the selected real ISSUE tests between the V2 record and retirement.
(in-package "SV")

(include-book "native-intake-writeback-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/append" :dir :system))

(local
 (defun s14-arithmetic-tests-binary-p (tests env)
   (if (endp tests) t
     (and (bitp (svex-eval (car tests) env))
          (s14-arithmetic-tests-binary-p (cdr tests) env)))))

(local
 (defthmd s14-binary-arithmetic-tests-and-their-conjunction-agree
   (implies (s14-arithmetic-tests-binary-p tests env)
     (and (bitp (svex-eval (s14-arithmetic-and tests) env))
          (iff (equal (svex-eval (s14-arithmetic-and tests) env) 1)
               (s14-reached-arithmetic-tests-pass-p tests env))))
   :hints (("Goal"
     :induct (s14-arithmetic-tests-binary-p tests env)
     :in-theory (union-theories '(s14-arithmetic-tests-binary-p s14-arithmetic-and
           s14-reached-arithmetic-tests-pass-p s14-reached-arithmetic-eval-and
           s14-reached-arithmetic-eval-integer endp bitp
           (:e integerp) (:e endp) (:e bitp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-fast-selected-ready-term-has-a-binary-result
   (bitp (svex-eval (s14-fast-source-ready role) env))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fast-source-ready s14-arithmetic-bank-ready
           s14-arithmetic-eval-known-word s14-arithmetic-eval-case-select
           s14-arithmetic-eval-case-equal s14-reached-arithmetic-eval-integer
           bitp (:e bitp) (:e integerp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fast-selected-ready-list-has-binary-results
   (s14-arithmetic-tests-binary-p (s14-fast-ready-terms roles) env)
   :hints (("Goal"
     :induct (s14-fast-ready-terms roles)
     :in-theory (union-theories '(s14-fast-ready-terms s14-arithmetic-tests-binary-p
           s14-fast-selected-ready-term-has-a-binary-result endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-the-fitted-fast-issue-guard-supplies-all-of-its-selected-tests
  (implies (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)
    (and (equal (svex-eval (s14-arithmetic-live-at pc 2) env) 1)
         (s14-reached-arithmetic-tests-pass-p
           (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)))
  :hints (("Goal"
    :use ((:instance s14-binary-arithmetic-tests-and-their-conjunction-agree
             (tests (cons (s14-arithmetic-live-at pc 2)
                          (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*)))))))
    :in-theory (union-theories '(s14-fast-live-data-guard s14-arithmetic-tests-binary-p
          s14-reached-arithmetic-tests-pass-p s14-fast-selected-ready-list-has-binary-results
          s14-arithmetic-live-uses-the-fitted-phase-contacts bitp
          (:e equal) (:e bitp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-individual-arithmetic-tests-pass-over-an-appended-list
   (implies (and (s14-reached-arithmetic-tests-pass-p left env)
                 (s14-reached-arithmetic-tests-pass-p right env))
     (s14-reached-arithmetic-tests-pass-p (append left right) env))
   :hints (("Goal"
     :induct (s14-reached-arithmetic-tests-pass-p left env)
     :in-theory (union-theories '(s14-reached-arithmetic-tests-pass-p binary-append
                 endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-fitted-fast-issue-tests-and-the-selected-b-supply-the-product-guard
  (implies (and (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)
                (implies (member-equal pc *s14-product-sites-using-retained-b*)
                  (integerp (svex-eval (s14-arithmetic-source-word "b") env))))
    (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1))
  :hints (("Goal"
    :cases ((member-equal pc *s14-product-sites-using-retained-b*))
    :use (s14-the-fitted-fast-issue-guard-supplies-all-of-its-selected-tests
          (:instance s14-individual-arithmetic-tests-pass-over-an-appended-list
            (left (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))))
            (right (if (member-equal pc *s14-product-sites-using-retained-b*)
                       (list (s14-arithmetic-known-word (s14-arithmetic-source-word "b"))) nil)))
          (:instance s14-reached-arithmetic-successful-tests-enable-the-guard
            (tests (cons (s14-arithmetic-live-at pc 2)
                     (append (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*)))
                       (if (member-equal pc *s14-product-sites-using-retained-b*)
                           (list (s14-arithmetic-known-word (s14-arithmetic-source-word "b"))) nil))))))
    :in-theory (union-theories '(s14-native-product-phase-guard s14-reached-arithmetic-tests-pass-p
          s14-arithmetic-eval-known-word (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fitted-fast-issue-tests-and-the-selected-b-supply-the-fast-writeback-guard
  (implies (and (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)
                (implies (member-equal pc '(29 37 38 39))
                  (integerp (svex-eval (s14-arithmetic-source-word "b") env))))
    (equal (svex-eval (s14-fast-writeback-data-guard pc) env) 1))
  :hints (("Goal"
    :cases ((member-equal pc '(29 37 38 39)))
    :in-theory (union-theories '(s14-fast-writeback-data-guard s14-arithmetic-and
          s14-arithmetic-eval-known-word s14-reached-arithmetic-eval-and
          s14-reached-arithmetic-eval-integer bitp (:e bitp) (:e integerp)
          (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
