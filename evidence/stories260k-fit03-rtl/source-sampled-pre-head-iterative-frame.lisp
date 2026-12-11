(in-package "SV")
(include-book "source-sampled-pre-head-exponential-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-before-iterative-retirement-a-quiet-clock-keeps-the-matched-reference-transaction-and-memory
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit))
       (code (car (s14-progress-decode pc pos))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-equal code '(9 11)) (< age 127)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (and (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
               (car cache) (cadr cache) marks)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks)
           (equal (s03-pre-head-saved-cursor next) after)
           (equal (acl2::tp-get :plan sampled-next) (acl2::tp-get :plan sampled))
           (equal (acl2::tp-get :ram sampled-next) (acl2::tp-get :ram sampled))
           (equal (acl2::tp-get :tape sampled-next) (acl2::tp-get :tape sampled))
           (equal (acl2::s03-sampled-decoded-transaction rom sampled-next)
                  (acl2::s03-sampled-decoded-transaction rom sampled)))))
  :hints (("Goal"
           :use (s03-a-fault-free-pre-head-clock-with-a-correct-retirement-preserves-the-complete-memory-invariant
                 s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 (:instance acl2::s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
                            (acl2::engine sampled) (acl2::rom rom) (acl2::marks marks))
                 (:instance s03-a-released-quiet-iterative-clock-before-retirement-advances-only-the-slot-age
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        member-equal (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
