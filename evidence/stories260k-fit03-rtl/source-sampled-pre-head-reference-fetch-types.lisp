(in-package "SV")
(include-book "source-pre-head-direct-fetch-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-row-types"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-direct-reference-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defun-sk s03-direct-template-address-kinds-p (operands)
  (forall arg
    (implies (and (natp arg) (< arg (len operands)))
      (let ((operand (nth arg operands)))
        (and (not (and (eq (car operand) :rom) (eq (cadr operand) :exp)))
             (implies (consp operand) (not (eq (s14-read-bank operand) :immediate)))))))))

(local (defthmd s03-a-checked-direct-operand-has-its-address-kind
  (let ((operand (nth arg (cddr (nth pc *s14-pc-insns*)))))
    (implies (s03-direct-fetch-operand-class-checked-p pc arg)
      (and (not (and (eq (car operand) :rom) (eq (cadr operand) :exp)))
           (implies (consp operand) (not (eq (s14-read-bank operand) :immediate))))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-direct-fetch-operand-class-checked-p s14-read-bank
                                        (:e s03-ordinary-reference-bank-row) (:e s03-scalar-bank-row)
                                        (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-checked-pre-head-templates-have-direct-address-kinds
  (implies (and (natp pc) (< pc 98))
    (s03-direct-template-address-kinds-p (cddr (nth pc *s14-pc-insns*))))
  :hints (("Goal"
           :expand ((s03-direct-template-address-kinds-p (cddr (nth pc *s14-pc-insns*))))
           :use ((:instance s03-each-numbered-direct-fetch-operand-has-a-checked-source-read-class
                            (arg (s03-direct-template-address-kinds-p-witness
                                  (cddr (nth pc *s14-pc-insns*)))))
                 (:instance s03-a-checked-direct-operand-has-its-address-kind
                            (arg (s03-direct-template-address-kinds-p-witness
                                  (cddr (nth pc *s14-pc-insns*))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-direct-template-tail-retains-the-direct-address-kinds
  (implies (and (consp operands) (s03-direct-template-address-kinds-p operands))
    (s03-direct-template-address-kinds-p (cdr operands)))
  :hints (("Goal"
           :expand ((s03-direct-template-address-kinds-p (cdr operands)))
           :use ((:instance s03-direct-template-address-kinds-p-necc
                            (arg (1+ (s03-direct-template-address-kinds-p-witness
                                      (cdr operands))))))
           :in-theory (e/d (nth len natp)
                           (s03-direct-template-address-kinds-p-necc))
           :do-not-induct t))))

(local (defthmd s03-the-declared-direct-operands-have-matching-reference-role-and-address-types
  (implies (s03-direct-template-address-kinds-p operands)
    (s03-reference-read-roles-match-their-key-types-p
      (s03-reference-template-read-roles operands)
      (acl2::tp-args operands indexes ram rom tape)))
  :hints (("Goal"
           :induct (len operands)
           :in-theory (union-theories '(s03-reference-read-roles-match-their-key-types-p
                                        s03-reference-template-read-roles acl2::tp-args len endp atom
                                        car-cons cdr-cons (:e equal) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use (s03-a-direct-template-tail-retains-the-direct-address-kinds
                 (:instance s03-direct-template-address-kinds-p-necc (arg 0))
                 (:instance s03-a-direct-template-read-resolves-to-the-same-address-bank
                            (operand (car operands))))
           :in-theory (union-theories '(s03-reference-read-roles-match-their-key-types-p
                                        s03-reference-template-read-roles acl2::tp-args nth len endp atom
                                        car-cons cdr-cons (:type-prescription len)
                                        (:e equal) (:e natp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-sampled-direct-fetch-arguments-have-the-address-types-of-the-fitted-direct-roles
  (b* ((cursor (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98))
      (s03-reference-read-roles-match-their-key-types-p
        (s03-reference-template-read-roles operands) (s03-sampled-direct-fetch-arguments tx))))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments (age 0))
                 s03-the-direct-sampled-reference-arguments-are-the-evaluated-declared-operands
                 s03-the-checked-pre-head-templates-have-direct-address-kinds
                 (:instance s03-the-declared-direct-operands-have-matching-reference-role-and-address-types
                            (operands (cddr (nth pc *s14-pc-insns*)))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
