(in-package "SV")
(include-book "source-pre-head-ordinary-reference-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-an-ordinary-argument-address-has-the-bank-and-word-width-of-its-template
  (let* ((bank (car template))
         (row (s03-ordinary-reference-bank-row bank))
         (key (acl2::tp-address template indexes)))
    (implies row
      (and (consp template)
           (<= (cadr row) 64)
           (equal (acl2::tp-read key ram rom tape) (acl2::tp-read key ram nil nil)))))
  :hints (("Goal"
           :in-theory (e/d (s03-ordinary-reference-bank-row acl2::tp-address acl2::tp-read assoc-equal)
                           (acl2::tp-get acl2::tp-indices))
           :do-not-induct t))))

(defthmd s03-the-numbered-ordinary-sampled-argument-is-its-signed-scratch-word
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (template (nth arg operands))
       (row (s03-ordinary-reference-bank-row (car template)))
       (key (acl2::tp-address template (cadr decoded)))
       (word (acl2::tp-read key (acl2::tp-get :ram sampled) nil nil))
       (selected (nth arg (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))))
    (implies (and (equal rom (acl2::stories260k-fixed-rom))
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg (len operands)) row)
      (and (equal selected (list key word)) (signed-byte-p 64 word))))
  :hints (("Goal"
           :use (stories260k-fit03-each-numbered-ordinary-sampled-scratch-operand-fits-its-signed-source-lane
                 (:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::rom rom) (acl2::sampled sampled) (acl2::arg arg))
                 (:instance s03-an-ordinary-argument-address-has-the-bank-and-word-width-of-its-template
                            (template (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(bitops::signed-byte-p-incr (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
