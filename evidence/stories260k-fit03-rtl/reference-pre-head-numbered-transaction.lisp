(in-package "ACL2")
(include-book "reference-pre-head-index-environment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s03-a-decoded-instruction-is-exactly-its-template-and-environment
  (let ((decoded (tp-decode block index)))
    (equal (list (car decoded) (cadr decoded)) decoded))
  :hints (("Goal"
           :in-theory (union-theories '(tp-decode car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s03-equal-reference-coordinates-deliver-identical-arguments
  (implies (s03-normalized-reference-index-environments-agree-p left right)
    (equal (tp-args operands left ram rom tape)
           (tp-args operands right ram rom tape)))
  :hints (("Goal"
           :induct (tp-args operands left ram rom tape)
           :in-theory (union-theories '(tp-args (:induction tp-args) car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-equal-reference-coordinates-resolve-the-same-reference-address
                            (address (car operands)))
                 (:instance s03-equal-reference-coordinates-evaluate-the-same-index-expression
                            (term (car operands)))))))

(defthmd s03-equal-reference-coordinates-evaluate-the-identical-full-transaction
  (implies (s03-normalized-reference-index-environments-agree-p left right)
    (equal (tp-transaction (list instruction left) ram rom tape)
           (tp-transaction (list instruction right) ram rom tape)))
  :hints (("Goal"
           :use ((:instance s03-equal-reference-coordinates-deliver-identical-arguments
                            (operands (cddr instruction)))
                 (:instance s03-equal-reference-coordinates-resolve-the-same-reference-address
                            (address (cadr instruction))))
           :in-theory (union-theories '(tp-transaction car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t)))
