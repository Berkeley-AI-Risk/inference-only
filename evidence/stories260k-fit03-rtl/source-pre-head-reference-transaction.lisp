(in-package "SV")
(include-book "source-pre-head-reference-instruction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-pre-head-numbered-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s03-the-selected-pre-head-template-has-the-numbered-site-arguments
  (b* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (insn (nth pc *s14-pc-insns*))
       (indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (and (equal (car decoded) insn)
           (acl2::s03-normalized-reference-index-environments-agree-p (cadr decoded) indexes))))
  :hints (("Goal"
           :use (stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                 (:instance acl2::stories260k-fit03-the-numbered-site-has-the-same-address-coordinates-as-the-decoded-reference-site
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
           :in-theory (union-theories '(acl2::s03-decoded-site-index-environment) (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-a-live-sampled-pre-head-instruction-computes-the-numbered-site-transaction
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (insn (nth pc *s14-pc-insns*))
       (indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (equal (acl2::s03-sampled-decoded-transaction rom sampled)
             (acl2::tp-transaction (list insn indexes)
               (acl2::tp-get :ram sampled) rom (acl2::tp-get :tape sampled)))))
  :hints (("Goal"
           :use (s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 (:instance acl2::s03-a-decoded-instruction-is-exactly-its-template-and-environment
                            (acl2::block (car (acl2::tp-get :plan sampled)))
                            (acl2::index (nfix (acl2::tp-get :index sampled))))
                 (:instance acl2::s03-equal-reference-coordinates-evaluate-the-identical-full-transaction
                            (acl2::instruction (nth pc *s14-pc-insns*))
                            (acl2::left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (acl2::right (acl2::s03-numbered-site-index-environment i j k ell pos))
                            (acl2::ram (acl2::tp-get :ram sampled)) (acl2::rom rom)
                            (acl2::tape (acl2::tp-get :tape sampled))))
           :expand ((acl2::s03-sampled-decoded-transaction rom sampled))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-instruction car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-a-sampled-decoded-transaction-retains-its-instruction-operator
  (equal (car (acl2::s03-sampled-decoded-transaction rom sampled))
         (caar (acl2::s03-sampled-decoded-instruction sampled)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction car-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-sampled-and-source-pre-head-retirement-clocks-agree
  (b* ((cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98)
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled))
      (equal (acl2::s03-reference-clock-retires-instruction-p rom sampled)
             (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                 s03-a-sampled-decoded-transaction-retains-its-instruction-operator
                 (:instance acl2::stories260k-fit03-the-sampled-reference-ram-changes-only-at-the-decoded-retirement-with-the-current-transaction
                            (acl2::rom rom) (acl2::engine sampled)))
           :in-theory (union-theories '(acl2::m5d-live-coordinate-p nfix (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-decoded-sampled-destination-is-the-numbered-site-destination
  (b* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (equal (acl2::tp-address (cadar decoded) (cadr decoded))
             (acl2::tp-address (cadr (nth pc *s14-pc-insns*)) indexes))))
  :hints (("Goal"
           :use (s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 (:instance acl2::s03-equal-reference-coordinates-resolve-the-same-reference-address
                            (acl2::left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (acl2::right (acl2::s03-numbered-site-index-environment i j k ell pos))
                            (acl2::address (cadar (acl2::s03-sampled-decoded-instruction sampled)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
