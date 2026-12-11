(in-package "ACL2")
(include-book "reference-sampled-fitted-site"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "../stage-47/reference-fitted-scalar-widths/reference-fitted-scalar-widths" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-sampled-shadow-inherits-the-live-plan-index-and-transaction
  (let* ((tape (tp-get :tape sampled))
         (rom (stories260k-fixed-rom)))
    (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                  (consp (tp-get :plan sampled))
                  (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor greedy)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit)))
      (equal (m5d-inflight rom sampled) (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-cached-sampled-transaction-at-an-aligned-site-uses-the-fresh-fitted-computation-prefix
                            (rom (stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p s03-reference-core-data
                                        m5d-engine-valid m5d-inflight m5d-fitted-prefix-transaction
                                        cons-equal natp nfix)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-aligned-sampled-transaction-fits-the-original-scalar-lanes-for-any-valid-token-tape
  (let* ((tape (tp-get :tape sampled))
         (rom (stories260k-fixed-rom)))
    (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                  (consp (tp-get :plan sampled))
                  (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor greedy)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit)) (m5dp-token-list-p tape))
      (m5d-original-scalar-transaction-fits (m5d-inflight rom sampled))))
  :hints (("Goal"
           :use (s03-the-sampled-shadow-inherits-the-live-plan-index-and-transaction
                 (:instance m5d-every-fitted-prefix-transaction-fits-the-original-scalar-lanes
                            (tape (tp-get :tape sampled))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
