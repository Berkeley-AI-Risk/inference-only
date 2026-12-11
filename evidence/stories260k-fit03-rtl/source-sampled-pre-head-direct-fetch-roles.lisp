(in-package "SV")
(include-book "source-sampled-pre-head-direct-reference-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-role-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-direct-role-list-has-one-entry-for-each-declared-operand
  (equal (len (s03-reference-template-read-roles operands)) (len operands))
  :hints (("Goal" :induct (len operands)
           :in-theory (e/d (len s03-reference-template-read-roles) (s14-read-bank)))))

(local (defthmd s03-retaining-the-indexed-lookup-suffix-preserves-numbered-direct-roles
  (implies (and (natp arg) (< arg (len roles)))
    (equal (nth arg (append roles suffix)) (nth arg roles)))
  :hints (("Goal" :induct (nth arg roles) :in-theory (enable nth len binary-append)))))

(local (defthmd s03-a-numbered-immediate-template-selects-the-immediate-role
  (implies (and (natp arg) (< arg (len operands)) (not (consp (nth arg operands))))
    (equal (nth arg (s03-reference-template-read-roles operands)) :immediate))
  :hints (("Goal" :induct (nth arg operands)
           :in-theory (e/d (s03-reference-template-read-roles nth len) (s14-read-bank))))))

(defthmd s03-a-direct-fetch-operand-selects-the-same-role-with-or-without-the-indexed-suffix
  (b* ((cursor (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (roles (s03-reference-template-read-roles operands))
       (observer-roles (cadr (nth pc *s260-mux-roles*))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg (len operands)))
      (and (equal (nth arg observer-roles) (nth arg roles))
           (implies (not (consp (nth arg operands))) (equal (nth arg observer-roles) :immediate)))))
  :hints (("Goal"
           :use ((:instance s03-the-fitted-pre-head-observer-uses-the-reference-order-and-direct-operand-count (age 0))
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments (age 0))
                 (:instance s03-the-direct-role-list-has-one-entry-for-each-declared-operand
                            (operands (cddr (nth pc *s14-pc-insns*))))
                 (:instance s03-a-numbered-immediate-template-selects-the-immediate-role
                            (operands (cddr (nth pc *s14-pc-insns*))))
                 (:instance s03-retaining-the-indexed-lookup-suffix-preserves-numbered-direct-roles
                            (roles (s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*))))
                            (suffix (case (car (nth pc *s14-pc-insns*))
                                      (:embed '(:weights)) (:lut '(:exp)) (otherwise nil)))))
           :in-theory (union-theories '(s03-reference-instruction-read-roles car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-matching-full-fetch-slot-is-a-matching-direct-fetch-slot
  (b* ((cursor (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (roles (s03-reference-template-read-roles operands))
       (observer-roles (cadr (nth pc *s260-mux-roles*)))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg (len roles))
                  (s03-role-reports-its-reference-argument-p (nth arg observer-roles) (nth arg (cadr tx)) rows))
      (s03-role-reports-its-reference-argument-p
        (nth arg roles) (nth arg (s03-sampled-direct-fetch-arguments tx)) rows)))
  :hints (("Goal"
           :use ((:instance s03-the-direct-role-list-has-one-entry-for-each-declared-operand
                            (operands (cddr (nth pc *s14-pc-insns*))))
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments (age 0))
                 s03-a-direct-fetch-operand-selects-the-same-role-with-or-without-the-indexed-suffix
                 s03-the-numbered-direct-fetch-arguments-agree-with-the-full-sampled-reference-transaction)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
