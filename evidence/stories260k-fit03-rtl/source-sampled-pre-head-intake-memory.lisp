(in-package "SV")
(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthm stories260k-fit03-every-released-fetch-or-wait-clock-preserves-sampled-memory-and-advances-to-the-next-age
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-equal age '(0 1))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail (car cache) (cadr cache) marks)
           (equal (s03-pre-head-saved-cursor next) after)
           (equal (acl2::tp-get :plan sampled-next) (acl2::tp-get :plan sampled))
           (equal (acl2::tp-get :ram sampled-next) (acl2::tp-get :ram sampled))
           (equal (acl2::s03-sampled-decoded-transaction rom sampled-next)
                  (acl2::s03-sampled-decoded-transaction rom sampled)))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-pre-head-clock-with-correct-retirement-preserves-the-sampled-memory-invariant
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (common (s260-source-configuration)))
                 s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 (:instance acl2::s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
                            (acl2::engine sampled) (acl2::rom rom) (acl2::marks marks)))
           :cases ((equal age 0))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        member-equal (:e equal) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
