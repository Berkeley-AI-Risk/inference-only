(in-package "SV")
(include-book "source-pre-head-wide-operand-coverage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-ordinary-reference-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-scalar-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthmd s03-the-reached-sampled-wide-argument-has-a-checked-template-and-pipeline-width
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (width (s03-wide-product-argument-width
                (car (acl2::s03-sampled-decoded-transaction rom sampled)) arg)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  width (not (s03-pre-head-projection-site-p pc)))
      (and (natp arg) (< arg 4) (< arg (len operands))
           (s03-wide-product-operand-template-covered-p pc arg (nth arg operands) width))))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (rom (acl2::stories260k-fixed-rom)))
                 s03-a-fitted-wide-product-argument-is-covered-by-its-declared-source-and-width)
           :in-theory (union-theories '(s03-wide-product-argument-width car-cons
                                        acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        (:e <) (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-product-lane-exceptions-have-the-same-width-at-every-array-index
  (and (iff (s03-product-exceptional-operand pc arg 0 0)
            (s03-product-exceptional-operand pc arg i j))
       (equal (car (s03-product-exceptional-operand pc arg 0 0))
              (car (s03-product-exceptional-operand pc arg i j))))
  :hints (("Goal" :in-theory (enable s03-product-exceptional-operand)))))

(defthmd s03-a-reached-wide-operand-fits-its-exceptional-source-width
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (exception (s03-product-exceptional-operand pc arg 0 0))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and exception
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (signed-byte-p (car exception) (cadr (nth arg args)))))
  :hints (("Goal"
           :use (s03-product-lane-exceptions-have-the-same-width-at-every-array-index
                 stories260k-fit03-the-active-sampled-transaction-satisfies-the-narrower-product-lane-widths)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-wide-ordinary-source-is-the-selected-scratch-bank
  (implies (eq (s03-wide-product-operand-source pc arg template) :ordinary)
    (s03-ordinary-reference-bank-row (car template)))
  :hints (("Goal" :in-theory (enable s03-wide-product-operand-source)))))

(local (defthm s03-the-wide-scalar-source-is-the-selected-named-bank
  (implies (eq (s03-wide-product-operand-source pc arg template) :scalar)
    (and (s03-scalar-bank-row (car template))
         (equal template (list (car template)))))
  :hints (("Goal" :in-theory (enable s03-wide-product-operand-source)))
  :rule-classes nil))

(defthmd s03-a-reached-wide-ordinary-operand-fits-its-original-source-width
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (template (nth arg operands))
       (value (cadr (nth arg (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg (len operands))
                  (eq (s03-wide-product-operand-source pc arg template) :ordinary)
                  (not (s03-product-exceptional-operand pc arg 0 0)))
      (signed-byte-p (s03-wide-product-operand-source-width pc arg template) value)))
  :hints (("Goal"
           :use ((:instance s03-the-wide-ordinary-source-is-the-selected-scratch-bank
                            (template (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                 (:instance s03-the-numbered-ordinary-sampled-argument-is-its-signed-scratch-word
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-each-numbered-ordinary-sampled-scratch-operand-fits-its-signed-source-lane
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-wide-product-operand-source-width car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-reached-wide-scalar-operand-fits-its-original-source-width
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (template (nth arg operands))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (value (cadr (nth arg (cadr tx)))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (natp arg) (< arg (len operands))
                  (eq (s03-wide-product-operand-source pc arg template) :scalar)
                  (not (s03-product-exceptional-operand pc arg 0 0)))
      (signed-byte-p (s03-wide-product-operand-source-width pc arg template) value)))
  :hints (("Goal"
           :use ((:instance s03-the-wide-scalar-source-is-the-selected-named-bank
                            (template (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                 (:instance s03-a-numbered-sampled-scalar-argument-is-its-marked-source-bank-word
                            (rom (acl2::stories260k-fixed-rom))
                            (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))))
                 s03-the-reached-sampled-pre-head-transaction-fits-the-original-scalar-lanes
                 (:instance s03-a-sampled-reference-scalar-argument-of-a-fitting-transaction-is-within-its-physical-width
                            (transaction (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))
                            (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))))
           :in-theory (union-theories '(s03-wide-product-operand-source-width car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
