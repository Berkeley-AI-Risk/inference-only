(in-package "SV")
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-service-owner"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd stories260k-fit03-a-released-pre-head-service-clock-before-retirement-keeps-the-transaction-and-marked-scalars
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv reference-next & commit) (acl2::ts-cycle pin edge rom sampled))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98) (natp age) (< age last-age)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
      (and (equal (acl2::tp-get :age reference-next) (1+ age))
           (equal (acl2::tp-get :plan reference-next) (acl2::tp-get :plan sampled))
           (equal (acl2::tp-get :index reference-next) (acl2::tp-get :index sampled))
           (equal (acl2::s03-sampled-decoded-transaction rom reference-next)
                  (acl2::s03-sampled-decoded-transaction rom sampled))
           (equal (acl2::tp-get :ram reference-next) (acl2::tp-get :ram sampled))
           (equal (acl2::s03-reference-clock-scratch-marks rom sampled marks) marks)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram reference-next) marks)
           (not (acl2::tp-get :tx reference-next)) (not commit))))
  :hints (("Goal"
           :use ((:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree)
                 (:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table)
                 (:instance acl2::s03-an-uncancelled-service-clock-before-retirement-keeps-the-active-transaction
                            (acl2::pins pin) (acl2::s sampled) (acl2::edge edge) (acl2::rom rom) (acl2::marks marks))
                 (:instance acl2::s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                            (acl2::pins pin) (acl2::s sampled) (acl2::edge edge) (acl2::rom rom) (acl2::field :ram))
                 (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                            (acl2::pins pin) (acl2::s sampled) (acl2::edge edge) (acl2::rom rom))
                 stories260k-fit03-a-released-matching-sampled-core-clock-preserves-all-marked-physical-scalars)
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p
                                        nfix natp (:e equal) (:e <) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
