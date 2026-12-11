(in-package "SV")
(include-book "source-sampled-pre-head-invariant-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-invariant-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-sampled-pre-head-memory-matches-p (prior rom sampled greedy tail shadow dirty marks)
  (b* ((cursor (s03-pre-head-saved-cursor prior))
       (ram (acl2::tp-get :ram sampled)))
    (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
         (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
         (acl2::s03-scratch-state-ready-p sampled marks)
         (s03-marked-ordinary-banks-agree-p prior ram marks)
         (s03-initialized-cache-matches-reference-p cursor prior ram))))

(defthm stories260k-fit03-a-released-pre-head-clock-with-correct-retirement-preserves-the-sampled-memory-invariant
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled marks))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
                  (implies retire (equal (s03-head-contact "result" pre) (loghead 64 value))))
      (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
                                          (car cache) (cadr cache) marks-next)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-pre-head-clock-advances-the-aligned-cursor-and-sampled-scratch-together
                            (common (s260-source-configuration)))
                 stories260k-fit03-a-released-matching-sampled-core-clock-maintains-physical-agreement-for-all-ready-cache-keys
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p (:e bitp)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
