(in-package "SV")
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-fitted-site"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-fresh-sampled-shadow-has-a-natural-transaction-index
  (implies (acl2::s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
    (natp (acl2::tp-get :index sampled)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-core-fresh-shadow-p
                                        acl2::s03-reference-core-matches-p acl2::s03-reference-core-data
                                        acl2::m5d-engine-valid cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-active-sampled-pre-head-transaction-is-the-fresh-reference-at-its-fitted-site
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (index (acl2::m5d-pc-index pc ell pos i j k))
       (tape (acl2::tp-get :tape sampled))
       (site (acl2::m5d-source-block pc ell pos))
       (ram (acl2::m5d-computational-prefix-at-site pc index ell pos rom tape)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (equal (acl2::s03-sampled-decoded-transaction rom sampled)
             (acl2::tp-transaction (acl2::tp-decode site index) ram rom tape))))
  :hints (("Goal"
           :use (m5d-running-hardware-has-the-source-coordinate
                 s03-a-fresh-sampled-shadow-has-a-natural-transaction-index
                 (:instance acl2::stories260k-fit03-a-cached-sampled-transaction-at-an-aligned-site-uses-the-fresh-fitted-computation-prefix
                            (acl2::rom rom) (acl2::sampled sampled) (acl2::greedy greedy) (acl2::tail tail)
                            (acl2::shadow shadow) (acl2::dirty dirty) (acl2::pc pc) (acl2::age age)
                            (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p acl2::s03-sampled-decoded-transaction
                                        acl2::s03-sampled-decoded-instruction acl2::nfix-when-natp
                                        nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
