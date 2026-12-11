(in-package "SV")
(include-book "source-pre-head-observer-reference-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampled-direct-fetch-arguments (tx)
  (if (member-eq (car tx) '(:embed :lut)) (butlast (cadr tx) 1) (cadr tx)))

(local (defthmd s03-age-zero-in-the-reference-is-before-retirement-for-every-operation
  (not (equal 0 (1- (acl2::tp-slot op))))
  :hints (("Goal" :in-theory (enable acl2::tp-slot) :do-not-induct t))))

(defthmd s03-an-age-zero-sampled-reference-edge-reports-only-the-direct-operand-reads
  (implies (equal (acl2::tp-get :age engine) 0)
    (equal (mv-nth 1 (acl2::ts-core-clock rom engine))
           (acl2::tp-reads (s03-sampled-direct-fetch-arguments (acl2::s03-sampled-decoded-transaction rom engine))
                           (acl2::tp-get :owner engine))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-core-clock acl2::s03-sampled-decoded-transaction
                                        acl2::s03-sampled-decoded-instruction s03-sampled-direct-fetch-arguments
                                        s03-age-zero-in-the-reference-is-before-retirement-for-every-operation
                                        mv-nth car-cons cdr-cons (:e nfix) (:e zp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-discarding-an-indexed-read-suffix-keeps-the-direct-arguments
  (implies (true-listp args)
    (equal (butlast (append args (list last)) 1) args))
  :hints (("Goal"
           :in-theory (enable butlast acl2::len-of-append acl2::take-of-len-free)
           :do-not-induct t))))

(local (defthmd s03-the-direct-argument-list-has-one-item-per-template
  (and (equal (len (acl2::tp-args operands indexes ram rom tape)) (len operands))
       (true-listp (acl2::tp-args operands indexes ram rom tape))
       (equal (len (s03-reference-template-read-roles operands)) (len operands)))
  :hints (("Goal"
           :induct (len operands)
           :in-theory (union-theories '(acl2::tp-args s03-reference-template-read-roles len true-listp
                                        atom endp car-cons cdr-cons (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-indexed-transaction-removes-only-its-appended-lookup-from-the-fetch-list
  (equal (s03-sampled-direct-fetch-arguments (acl2::tp-transaction decoded ram rom tape))
         (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape))
  :hints (("Goal"
           :use ((:instance s03-the-direct-argument-list-has-one-item-per-template
                            (operands (cddar decoded)) (indexes (cadr decoded))))
           :in-theory (union-theories '(s03-sampled-direct-fetch-arguments acl2::tp-transaction
                                        s03-discarding-an-indexed-read-suffix-keeps-the-direct-arguments
                                        car-cons cdr-cons member-equal (:e equal) (:e eq) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-aligned-reference-fetch-list-and-direct-roles-have-the-same-length
  (b* ((cursor (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (roles (s03-reference-template-read-roles operands))
       (args (s03-sampled-direct-fetch-arguments tx)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98))
      (and (equal (len args) (len roles))
           (equal (mv-nth 1 (acl2::ts-core-clock rom sampled))
                  (acl2::tp-reads args (acl2::tp-get :owner sampled))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table (age 0))
                 (:instance s03-an-age-zero-sampled-reference-edge-reports-only-the-direct-operand-reads
                            (engine sampled))
                 (:instance s03-the-indexed-transaction-removes-only-its-appended-lookup-from-the-fetch-list
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-direct-argument-list-has-one-item-per-template
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))))
           :in-theory (set-difference-theories
                        (union-theories '(acl2::s03-sampled-decoded-transaction car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
