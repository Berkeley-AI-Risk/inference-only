(in-package "SV")
(include-book "source-pre-head-reference-fresh-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "../stage-47/reference-fitted-scalar-widths/reference-fitted-scalar-widths" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-source-scalar-bank-row-has-the-original-signed-word-width
  (let ((row (s03-scalar-bank-row bank)))
    (implies row
      (and (nth 4 row) (posp (nth 4 row))
           (equal (acl2::m5d-original-scalar-width bank) (nth 4 row)))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row acl2::m5d-original-scalar-width assoc-equal)
           :do-not-induct t))))

(local (defthmd s03-a-required-position-in-the-scalar-arguments-fits-its-declared-width
  (implies (and (acl2::m5d-original-scalar-arguments-fit args)
                (natp arg) (< arg (len args)))
    (acl2::m5d-original-scalar-value-fits (car (nth arg args)) (cadr (nth arg args))))
  :hints (("Goal"
           :induct (nth arg args)
           :in-theory (e/d (acl2::m5d-original-scalar-arguments-fit nth len)
                           (acl2::m5d-original-scalar-value-fits))))))

(defthmd s03-the-reached-sampled-pre-head-transaction-fits-the-original-scalar-lanes
  (let ((rom (acl2::stories260k-fixed-rom))
        (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled)))
      (acl2::m5d-original-scalar-transaction-fits
        (acl2::s03-sampled-decoded-transaction rom sampled))))
  :hints (("Goal"
           :use (m5d-running-hardware-has-the-source-coordinate
                 (:instance stories260k-fit03-the-active-sampled-pre-head-transaction-is-the-fresh-reference-at-its-fitted-site
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::m5d-every-fitted-prefix-transaction-fits-the-original-scalar-lanes
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)
                            (acl2::tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(acl2::m5d-fitted-prefix-transaction
                                        s03-sampled-source-cursor-aligned-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-sampled-reference-scalar-argument-of-a-fitting-transaction-is-within-its-physical-width
  (let* ((args (cadr transaction))
         (pair (nth arg args))
         (row (s03-scalar-bank-row bank)))
    (implies (and (acl2::m5d-original-scalar-transaction-fits transaction)
                  row (natp arg) (< arg (len args))
                  (equal (car pair) (list bank)))
      (signed-byte-p (nth 4 row) (cadr pair))))
  :hints (("Goal"
           :use (s03-the-source-scalar-bank-row-has-the-original-signed-word-width
                 (:instance s03-a-required-position-in-the-scalar-arguments-fits-its-declared-width
                            (args (cadr transaction))))
           :in-theory (union-theories '(acl2::m5d-original-scalar-transaction-fits
                                        acl2::m5d-original-scalar-value-fits
                                        car-cons cdr-cons (:e posp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
