(in-package "SV")
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-preservation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-resolving-a-reference-destination-preserves-its-bank
  (equal (car (acl2::tp-address destination indexes)) (car destination))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-address car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s03-the-ordinary-scratch-clock-uses-the-sampled-destination-and-updates
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (next-reference (mv-nth 0 (acl2::ts-core-clock rom sampled)))
       (current-result (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (updated (s03-reference-ordinary-scratch-after-clock
                  cursor current-result (acl2::tp-get :ram sampled) marks)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98)
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled))
      (and (equal (car updated) (acl2::tp-get :ram next-reference))
           (equal (cdr updated) (acl2::s03-reference-clock-scratch-marks rom sampled marks)))))
  :hints (("Goal"
           :use (s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 s03-the-decoded-sampled-destination-is-the-numbered-site-destination
                 (:instance acl2::stories260k-fit03-the-sampled-reference-ram-changes-only-at-the-decoded-retirement-with-the-current-transaction
                            (acl2::rom rom) (acl2::engine sampled)))
           :in-theory (union-theories '(s03-reference-ordinary-scratch-after-clock
                                        acl2::s03-numbered-site-index-environment
                                        acl2::s03-reference-clock-scratch-marks
                                        acl2::s14-marks-after-instruction acl2::s03-sampled-decoded-instruction
                                        s03-resolving-a-reference-destination-preserves-its-bank
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-pre-head-clock-keeps-ordinary-scratch-aligned-with-the-sampled-reference
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (ram (acl2::tp-get :ram sampled))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled))
       (result (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (next-reference (mv-nth 0 (acl2::ts-core-clock rom sampled)))
       (next-marks (acl2::s03-reference-clock-scratch-marks rom sampled marks)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (implies retire (equal (s03-head-contact "result" pre) (loghead 64 result)))
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (s03-marked-ordinary-banks-agree-p prior ram marks))
      (and (s03-marked-ordinary-banks-agree-p next (acl2::tp-get :ram next-reference) next-marks)
           (acl2::s03-scratch-state-ready-p next-reference next-marks)
           (acl2::s03-sampled-latched-transaction-matches-p rom next-reference))))
  :hints (("Goal"
           :use (s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 s03-the-ordinary-scratch-clock-uses-the-sampled-destination-and-updates
                 (:instance stories260k-fit03-a-released-pre-head-clock-preserves-agreement-on-all-ordinary-scratch-words-marked-by-the-reference
                            (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
                            (ram (acl2::tp-get :ram sampled)))
                 (:instance acl2::stories260k-fit03-the-sampled-reference-clock-preserves-definedness-through-the-actual-sampled-plan
                            (acl2::rom rom) (acl2::engine sampled) (acl2::marks marks))
                 (:instance acl2::stories260k-fit03-the-sampled-reference-engine-latches-the-current-transaction-until-retirement
                            (acl2::rom rom) (acl2::engine sampled)))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
