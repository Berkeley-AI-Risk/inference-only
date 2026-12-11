(in-package "SV")
(include-book "source-sampled-pre-head-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-released-pre-head-clock-advances-the-aligned-cursor-and-sampled-scratch-together
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled))
       (result (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (next-marks (acl2::s03-reference-clock-scratch-marks rom sampled marks)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
                  (implies retire (equal (s03-head-contact "result" pre) (loghead 64 result)))
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (s03-marked-ordinary-banks-agree-p prior (acl2::tp-get :ram sampled) marks))
      (and (s03-sampled-source-cursor-aligned-p next rom sampled-next greedy-next tail (car cache) (cadr cache))
           (s03-marked-ordinary-banks-agree-p next (acl2::tp-get :ram sampled-next) next-marks)
           (acl2::s03-scratch-state-ready-p sampled-next next-marks)
           (acl2::s03-sampled-latched-transaction-matches-p rom sampled-next))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-pre-head-clock-keeps-ordinary-scratch-aligned-with-the-sampled-reference
                 (:instance stories260k-fit03-the-physical-pre-head-cursor-and-the-sampled-reference-advance-together
                            (pins pin))
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                            (pins pin)))
           :in-theory (union-theories '(nth car-cons cdr-cons (:e bitp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
