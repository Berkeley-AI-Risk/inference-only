(in-package "SV")
(include-book "source-sampled-pre-head-reference-scalar-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-addresses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "../stage-23/reference-fitted-scratch-writes/reference-fitted-scratch-writes" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-each-ordinary-output-bank-has-the-signed-width-of-its-fitted-scratch-lane
  (let ((row (s03-ordinary-reference-bank-row bank))
        (type (acl2::m5d-scratch-type bank)))
    (implies row
      (and type (equal (cadr type) (cadr row)) (equal (caddr type) 1))))
  :hints (("Goal"
           :in-theory (enable s03-ordinary-reference-bank-row acl2::m5d-scratch-type assoc-equal)
           :do-not-induct t))))

(local (defthmd s03-the-fitted-scratch-write-contract-bounds-the-selected-observer-value
  (let* ((bank (car (nth 2 tx))) (row (s03-ordinary-reference-bank-row bank)))
    (implies (and row (acl2::m5d-scratch-write-fits tx))
      (signed-byte-p (cadr row) (nth 3 tx))))
  :hints (("Goal"
           :use ((:instance s03-each-ordinary-output-bank-has-the-signed-width-of-its-fitted-scratch-lane
                            (bank (car (nth 2 tx)))))
           :in-theory (union-theories '(acl2::m5d-scratch-write-fits acl2::m5d-scratch-value-fits (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-reached-sampled-ordinary-retirement-value-fits-its-exact-signed-lane
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (row (s03-ordinary-reference-bank-row (car (nth 2 tx)))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98) row)
      (signed-byte-p (cadr row) (nth 3 tx))))
  :hints (("Goal"
           :use (m5d-running-hardware-has-the-source-coordinate
                 (:instance stories260k-fit03-the-active-sampled-pre-head-transaction-is-the-fresh-reference-at-its-fitted-site
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::m5d-fitted-every-scheduled-scratch-store-value-fits
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)
                            (acl2::tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-fitted-scratch-write-contract-bounds-the-selected-observer-value
                            (tx (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))))
           :in-theory (union-theories '(acl2::m5d-fitted-prefix-transaction s03-sampled-source-cursor-aligned-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-fitted-scalar-result-width-is-the-observed-register-width
  (implies (s03-scalar-bank-row bank)
    (and (posp (nth 4 (s03-scalar-bank-row bank)))
         (equal (acl2::m5d-original-scalar-width bank) (nth 4 (s03-scalar-bank-row bank)))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row acl2::m5d-original-scalar-width assoc-equal)
           :do-not-induct t))))

(defthmd s03-the-reached-sampled-scalar-retirement-value-fits-its-exact-signed-lane
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-scalar-bank-row bank) (equal (nth 2 tx) (list bank)))
      (signed-byte-p (nth 4 (s03-scalar-bank-row bank)) (nth 3 tx))))
  :hints (("Goal"
           :use (s03-the-fitted-scalar-result-width-is-the-observed-register-width
                 s03-the-reached-sampled-pre-head-transaction-fits-the-original-scalar-lanes)
           :in-theory (union-theories '(acl2::m5d-original-scalar-transaction-fits acl2::m5d-original-scalar-value-fits
                                        car-cons cdr-cons (:e posp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
