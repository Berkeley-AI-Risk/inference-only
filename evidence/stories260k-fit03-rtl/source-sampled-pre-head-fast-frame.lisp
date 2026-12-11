(in-package "SV")
(include-book "source-pre-head-fast-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-a-released-fast-pre-head-clock-preserves-complete-memory-with-a-correct-retirement-value
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled marks))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (not (member-equal code '(2 9 11)))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (implies (equal age 7) (equal (s03-head-contact "result" pre) (loghead 64 value))))
      (and (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
               (car cache) (cadr cache) marks-next)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks-next))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-pre-head-clock-with-correct-retirement-preserves-the-sampled-memory-invariant
                 stories260k-fit03-a-released-matching-sampled-core-clock-preserves-all-marked-physical-scalars
                 s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                            (common (s260-source-configuration)) (pins pin)))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        member-equal (:e equal)) (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-before-fast-retirement-the-released-source-and-reference-keep-the-current-transaction-ready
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
                  (< age 7) (not (member-equal code '(2 9 11)))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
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
           :use (s03-a-released-fast-pre-head-clock-preserves-complete-memory-with-a-correct-retirement-value
                 s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 (:instance acl2::s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
                            (acl2::engine sampled) (acl2::rom rom) (acl2::marks marks))
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (common (s260-source-configuration)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins pin)))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        member-equal (:e equal) (:e <)) (theory 'minimal-theory))
           :do-not-induct t)))
