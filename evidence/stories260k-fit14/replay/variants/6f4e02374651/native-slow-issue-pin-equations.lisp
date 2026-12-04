(in-package "SV")

(include-book "native-slow-issue-pin-cones" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun s14-slow-issue-any-one (terms env)
  (if (endp terms) nil
    (or (equal (svex-eval (car terms) env) 1)
        (s14-slow-issue-any-one (cdr terms) env))))

(local
 (defthmd s14-slow-issue-or-eval
   (equal (svex-eval (s14-slow-issue-or terms) env)
          (if (s14-slow-issue-any-one terms env) 1 0))
   :hints (("Goal" :induct (s14-slow-issue-or terms)
     :in-theory (union-theories '(s14-slow-issue-or s14-slow-issue-any-one
                    s14-arithmetic-eval-case-select s14-arithmetic-eval-case-equal
                    s14-slow-issue-eval-integer svex-eval-of-quoted
                    (:e svex-kind) (:e svex-quote->val)
                    bitp (:e bitp) (:e equal) (:e integerp) car-cons cdr-cons)
                 (theory 'minimal-theory))))))

(local
 (defthmd s14-slow-issue-any-one-of-the-listed-sites
   (implies (and (member-equal pc sites)
                 (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1))
     (s14-slow-issue-any-one (s14-slow-issue-site-launches sites rootp) env))
   :hints (("Goal" :induct (s14-slow-issue-site-launches sites rootp)
     :in-theory (union-theories '(s14-slow-issue-any-one s14-slow-issue-site-launches
                 member-equal endp (:e endp) car-cons cdr-cons)
                (theory 'minimal-theory))))))

(defthmd s14-slow-issue-a-checked-pc-qualifies-its-shared-launch-cone
  (implies (and (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1))
    (equal (svex-eval (s14-slow-issue-launch-guard rootp) env) 1))
  :hints (("Goal"
    :use ((:instance s14-slow-issue-any-one-of-the-listed-sites
                   (sites (if rootp *s14-root-sites* *s14-div-sites*))))
    :in-theory (union-theories '(s14-slow-issue-launch-guard s14-slow-issue-or-eval)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-slow-issue-pairs-agree (pairs env)
  (if (endp pairs) t
    (and (equal (svex-eval (caar pairs) env) (svex-eval (cdar pairs) env))
         (s14-slow-issue-pairs-agree (cdr pairs) env))))

(local
 (defthmd s14-slow-issue-no-differences-means-all-pairs-agree
   (iff (s14-slow-issue-any-one (s14-slow-issue-differences pairs) env)
        (not (s14-slow-issue-pairs-agree pairs env)))
   :hints (("Goal" :induct (s14-slow-issue-differences pairs)
     :in-theory (union-theories '(s14-slow-issue-differences s14-slow-issue-pairs-agree
                    s14-slow-issue-any-one s14-public-bit-difference-means-unequal
                    (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))))))

(defthmd s14-slow-issue-all-fitted-comparisons-agree-on-the-launch
  (implies (and (booleanp rootp)
                (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1))
    (s14-slow-issue-pairs-agree (s14-slow-issue-comparisons rootp) env))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use (s14-slow-issue-a-checked-pc-qualifies-its-shared-launch-cone
          s14-fit14-root-issue-observer-matches-the-launched-request
          s14-fit14-divider-issue-observer-matches-the-launched-request
          (:instance s14-arithmetic-eval-case-select
                     (guard (s14-slow-issue-launch-guard rootp))
                     (set (s14-slow-issue-or (s14-slow-issue-differences
                                               (s14-slow-issue-comparisons rootp))))
                     (unset 0)))
    :in-theory (union-theories '(s14-slow-issue-checked-cone s14-slow-issue-or-eval
                   s14-slow-issue-no-differences-means-all-pairs-agree booleanp (:e bitp) (:e equal))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-slow-issue-compare-selects-the-checked-term-pair
  (implies (and (s14-slow-issue-pairs-agree pairs env)
                (member-equal (cons left right) pairs))
    (equal (svex-eval left env) (svex-eval right env)))
  :hints (("Goal" :induct (s14-slow-issue-pairs-agree pairs env)
    :in-theory (union-theories '(s14-slow-issue-pairs-agree member-equal endp
                   (:e endp) car-cons cdr-cons)
                (theory 'minimal-theory)))))
