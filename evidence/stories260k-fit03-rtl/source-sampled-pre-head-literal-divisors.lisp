(in-package "SV")
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defund s03-the-numbered-divider-template-has-a-positive-literal-or-its-expected-memory-operand-p (pc)
  (let* ((instruction (nth pc *s14-pc-insns*))
         (source (cadddr instruction)))
    (case pc
      ((8 65 96) (and (equal (car instruction) :div) (equal source '(:den))))
      (52 (and (equal (car instruction) :div) (equal source '(:sum (acl2::head acl2::i)))))
      (82 (and (equal (car instruction) :div) (equal source '(:a))))
      (otherwise (implies (equal (car instruction) :div) (posp source)))))))

(local (defun s03-all-numbered-divisor-templates-below-p (count)
  (if (zp count) t
    (and (s03-the-numbered-divider-template-has-a-positive-literal-or-its-expected-memory-operand-p (1- count))
         (s03-all-numbered-divisor-templates-below-p (1- count))))))

(local (defthmd s03-the-complete-pre-head-template-matches-the-checked-divisor-classification
  (s03-all-numbered-divisor-templates-below-p 98)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-all-numbered-divisor-templates-below-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-bounded-divisor-template-classification-applies-to-each-reached-pc
  (implies (and (natp pc) (< pc (nfix count)) (s03-all-numbered-divisor-templates-below-p count))
    (s03-the-numbered-divider-template-has-a-positive-literal-or-its-expected-memory-operand-p pc))
  :hints (("Goal"
           :induct (s03-all-numbered-divisor-templates-below-p count)
           :in-theory (e/d (s03-all-numbered-divisor-templates-below-p)
                           (s03-the-numbered-divider-template-has-a-positive-literal-or-its-expected-memory-operand-p))))))

(defthmd s03-the-reference-program-uses-only-five-memory-sourced-pre-head-divisor-sites
  (let ((insn (nth pc *s14-pc-insns*)))
    (implies (and (natp pc) (< pc 98) (equal (car insn) :div))
      (case pc
        ((8 65 96) (equal (cadddr insn) '(:den)))
        (52 (equal (cadddr insn) '(:sum (acl2::head acl2::i))))
        (82 (equal (cadddr insn) '(:a)))
        (otherwise (posp (cadddr insn))))))
  :hints (("Goal"
           :use (s03-the-complete-pre-head-template-matches-the-checked-divisor-classification
                 (:instance s03-the-bounded-divisor-template-classification-applies-to-each-reached-pc
                            (count 98)))
           :in-theory (enable s03-the-numbered-divider-template-has-a-positive-literal-or-its-expected-memory-operand-p)
           :do-not-induct t)))

(local (defthmd s03-the-reference-transaction-preserves-its-template-operation
  (equal (car (acl2::tp-transaction (list insn indexes) ram rom tape)) (car insn))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-transaction car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-positive-numbered-literal-divisor-is-the-reference-transaction-divisor
  (implies (and (equal (car insn) :div) (posp (cadddr insn)))
    (equal (cadadr (cadr (acl2::tp-transaction (list insn indexes) ram rom tape))) (cadddr insn)))
  :hints (("Goal"
           :expand ((acl2::tp-args (cddr insn) indexes ram rom tape)
                    (acl2::tp-args (cdddr insn) indexes ram rom tape))
           :in-theory (union-theories '(acl2::tp-transaction acl2::tp-index posp
                                        car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-sampled-reference-divisor-is-positive-where-the-fitted-template-uses-a-literal
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car tx) :div)
                  (not (member-equal pc '(8 52 65 82 96))))
      (posp (cadadr (cadr tx)))))
  :hints (("Goal"
           :use (stories260k-fit03-a-live-sampled-pre-head-instruction-computes-the-numbered-site-transaction
                 s03-the-reference-program-uses-only-five-memory-sourced-pre-head-divisor-sites
                 (:instance s03-the-reference-transaction-preserves-its-template-operation
                            (insn (nth pc *s14-pc-insns*))
                            (indexes (acl2::s03-numbered-site-index-environment i j k ell pos))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-a-positive-numbered-literal-divisor-is-the-reference-transaction-divisor
                            (insn (nth pc *s14-pc-insns*))
                            (indexes (acl2::s03-numbered-site-index-environment i j k ell pos))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
