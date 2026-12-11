(in-package "SV")
(include-book "source-pre-head-issued-word-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-direct-reference-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defun s03-argument-list-contains-only-address-and-value-pairs-p (args)
  (if (endp args) (not args)
    (and (s03-reference-argument-pair-p (car args))
         (s03-argument-list-contains-only-address-and-value-pairs-p (cdr args))))))

(local (defthmd s03-evaluating-reference-templates-produces-one-pair-per-template
  (let ((args (acl2::tp-args operands indexes ram rom tape)))
    (and (s03-argument-list-contains-only-address-and-value-pairs-p args)
         (equal (len args) (len operands))))
  :hints (("Goal" :induct (len operands)
           :in-theory (union-theories '(acl2::tp-args s03-argument-list-contains-only-address-and-value-pairs-p
                                        s03-reference-argument-pair-p len atom endp car-cons cdr-cons
                                        (:e consp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-appending-an-indexed-argument-pair-keeps-the-argument-list-shaped
  (implies (and (s03-argument-list-contains-only-address-and-value-pairs-p args)
                (s03-reference-argument-pair-p arg))
    (and (s03-argument-list-contains-only-address-and-value-pairs-p (append args (list arg)))
         (equal (len (append args (list arg))) (1+ (len args)))))
  :hints (("Goal" :induct (len args)
           :in-theory (union-theories '(s03-argument-list-contains-only-address-and-value-pairs-p
                                        binary-append len endp car-cons cdr-cons (:e consp) (:e equal)
                                        (:e binary-+) associativity-of-+ acl2::fold-consts-in-+)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-indexed-or-unindexed-transaction-produces-the-checked-argument-list-shape
  (let ((args (cadr (acl2::tp-transaction decoded ram rom tape))))
    (and (s03-argument-list-contains-only-address-and-value-pairs-p args)
         (equal (len args)
                (+ (len (cddar decoded)) (if (member-equal (caar decoded) '(:embed :lut)) 1 0)))))
  :hints (("Goal"
           :use ((:instance s03-evaluating-reference-templates-produces-one-pair-per-template
                            (operands (cddar decoded)) (indexes (cadr decoded))))
           :in-theory (union-theories '(acl2::tp-transaction s03-reference-argument-pair-p
                                        s03-appending-an-indexed-argument-pair-keeps-the-argument-list-shaped
                                        member-equal car-cons cdr-cons (:e consp) (:e equal) (:e eql)
                                        (:e binary-+) acl2::unicity-of-0)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-numbered-reference-arguments-are-pairs-and-the-list-is-proper
  (implies (s03-argument-list-contains-only-address-and-value-pairs-p args)
    (and (true-listp args)
         (implies (and (natp arg) (< arg (len args))) (s03-reference-argument-pair-p (nth arg args)))))
  :hints (("Goal" :induct (nth arg args)
           :in-theory (e/d (s03-argument-list-contains-only-address-and-value-pairs-p len nth true-listp)
                           (s03-reference-argument-pair-p))
           :do-not '(generalize eliminate-destructors)))))

(defthmd s03-the-pre-head-issue-argument-shape-matches-the-direct-port-count-and-indexed-response
  (let* ((cursor (list 1 0 pc age i j k ell pos limit))
         (tx (acl2::s03-sampled-decoded-transaction rom sampled))
         (op (car tx))
         (args (cadr tx))
         (ports (s260-operation-arity op)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98))
      (and (true-listp args)
           (equal (len args) (+ ports (if (member-equal op '(:embed :lut)) 1 0)))
           (implies (and (natp arg) (< arg (len args)))
             (s03-reference-argument-pair-p (nth arg args))))))
  :hints (("Goal"
           :use ((:instance s03-an-indexed-or-unindexed-transaction-produces-the-checked-argument-list-shape
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-numbered-reference-arguments-are-pairs-and-the-list-is-proper
                            (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
                 s03-the-fitted-pre-head-observer-uses-the-reference-order-and-direct-operand-count)
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
