(in-package "SV")
(include-book "source-sampled-pre-head-scalar-fetch-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-pre-head-scratch-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-named-scalar-address-is-a-scratch-key
  (implies (s03-scalar-bank-row bank)
    (and (equal (acl2::tp-address (list bank) indexes) (list bank))
         (not (acl2::s14-outside-scratch bank))
         (equal (s14-read-bank (list bank)) bank)
         (equal (acl2::tp-read (list bank) ram rom tape)
                (acl2::tp-read (list bank) ram nil nil))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row assoc-equal acl2::tp-address acl2::tp-indices
                              s14-read-bank acl2::s14-outside-scratch acl2::tp-read)
           :do-not-induct t))))

(local (defthmd s03-a-numbered-scalar-template-needs-the-named-source-bank
  (implies (and (natp arg) (< arg (len operands))
                (equal (nth arg operands) (list bank))
                (equal (s14-read-bank (list bank)) bank))
    (s14-uses-bank operands bank))
  :hints (("Goal" :induct (nth arg operands)
           :in-theory (e/d (nth len s14-uses-bank) (s14-read-bank))))))

(local (defthmd s03-a-numbered-named-scalar-operand-is-marked-in-ready-scratch
  (implies (and (natp arg) (< arg (len operands))
                (acl2::s14-ready-scratch-args operands indexes marks)
                (equal (nth arg operands) (list bank))
                (equal (acl2::tp-address (list bank) indexes) (list bank))
                (not (acl2::s14-outside-scratch bank)))
    (acl2::s14-word-defined (list bank) marks))
  :hints (("Goal" :induct (nth arg operands)
           :in-theory (e/d (nth len acl2::s14-ready-scratch-args)
                           (acl2::tp-address acl2::s14-outside-scratch acl2::s14-word-defined))))))

(local (defthmd s03-a-nonempty-numbered-value-is-within-the-list
  (implies (and (natp arg) (nth arg values))
    (< arg (len values)))
  :hints (("Goal" :induct (nth arg values)
           :in-theory (enable nth len)))))

(local (defthmd s03-the-sampled-decoder-uses-the-ready-reference-scratch-operands
  (let ((decoded (acl2::s03-sampled-decoded-instruction sampled)))
    (implies (and (consp (acl2::tp-get :plan sampled))
                  (acl2::s03-scratch-state-ready-p sampled marks))
      (acl2::s14-ready-scratch-args (cddar decoded) (cadr decoded) marks)))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-a-ready-common-reference-engine-has-a-defined-scratch-read-for-each-decoded-operand
                            (acl2::engine-state sampled) (acl2::marks marks)))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-instruction) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-numbered-sampled-scalar-argument-is-its-marked-source-bank-word
  (b* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (keys (cddr (nth pc *s14-pc-insns*)))
       (values (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (key (list bank))
       (word (acl2::tp-read key (acl2::tp-get :ram sampled) nil nil)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (natp arg) (< arg (len operands))
                  (s03-scalar-bank-row bank) (equal (nth arg operands) key))
      (and (s14-uses-bank keys bank)
           (acl2::s14-word-defined key marks)
           (< arg (len values))
           (equal (nth arg values) (list key word)))))
  :hints (("Goal"
           :use (s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 s03-the-sampled-decoder-uses-the-ready-reference-scratch-operands
                 (:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::sampled sampled) (acl2::rom rom) (acl2::arg arg))
                 (:instance s03-a-named-scalar-address-is-a-scratch-key
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-a-numbered-scalar-template-needs-the-named-source-bank
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled))))
                 (:instance s03-a-numbered-named-scalar-operand-is-marked-in-ready-scratch
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                 (:instance s03-a-nonempty-numbered-value-is-within-the-list
                            (values (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))))
           :in-theory (union-theories '(car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
