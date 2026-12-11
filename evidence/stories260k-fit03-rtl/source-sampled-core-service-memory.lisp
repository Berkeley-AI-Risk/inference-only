(in-package "SV")
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-core-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-matched-reference-core-data-fixes-the-sampled-pre-head-memory-invariant
  (implies (and (equal (acl2::s03-reference-core-data left) (acl2::s03-reference-core-data right))
                (equal (acl2::tp-get :plan left) (acl2::tp-get :plan right)))
    (equal (s03-sampled-pre-head-memory-matches-p source rom left greedy tail shadow dirty marks)
           (s03-sampled-pre-head-memory-matches-p source rom right greedy tail shadow dirty marks)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        acl2::s03-sampled-core-fresh-shadow-p acl2::s03-reference-core-matches-p
                                        acl2::s03-reference-core-data acl2::s03-sampled-latched-transaction-matches-p
                                        acl2::s03-sampled-decoded-transaction acl2::s03-sampled-decoded-instruction
                                        acl2::s03-scratch-state-ready-p cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (make-event
  (b* ((service '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
       (core '(mv-nth 0 (acl2::ts-core-clock rom sampled)))
       (fields '(:age :index :owner :ram :tape :txn :plan))
       (instances
        (loop$ for field in fields collect
          `(:instance acl2::s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                      (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled)
                      (acl2::field ,field)))))
    `(defthmd s03-the-active-service-successor-has-the-core-successors-transaction-memory-and-plan
       (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled))
                     (consp (acl2::tp-get :plan sampled))
                     (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
         (and (equal (acl2::s03-reference-core-data ,service) (acl2::s03-reference-core-data ,core))
              (equal (acl2::tp-get :plan ,service) (acl2::tp-get :plan ,core))))
       :hints (("Goal"
                :use ,instances
                :in-theory (union-theories '(acl2::s03-reference-core-data (:e member-equal) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t))))))

(defthmd s03-the-active-reference-service-successor-obeys-the-same-source-memory-invariant-as-the-core-successor
  (let ((service (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
        (core (mv-nth 0 (acl2::ts-core-clock rom sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled))
                  (consp (acl2::tp-get :plan sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
      (equal (s03-sampled-pre-head-memory-matches-p source rom service greedy tail shadow dirty marks)
             (s03-sampled-pre-head-memory-matches-p source rom core greedy tail shadow dirty marks))))
  :hints (("Goal"
           :use (s03-the-active-service-successor-has-the-core-successors-transaction-memory-and-plan
                 (:instance s03-matched-reference-core-data-fixes-the-sampled-pre-head-memory-invariant
                            (left (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
                            (right (mv-nth 0 (acl2::ts-core-clock rom sampled)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(defthmd stories260k-fit03-a-released-service-clock-with-correct-retirement-preserves-the-sampled-memory-invariant
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv source-next pre &) (s03-work-edge env))
       ((mv service-next & &) (acl2::ts-cycle pins edge rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled marks))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
                  (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (implies retire (equal (s03-head-contact "result" pre) (loghead 64 value))))
      (s03-sampled-pre-head-memory-matches-p source-next rom service-next greedy-next tail
                                          (car cache) (cadr cache) marks-next)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-pre-head-clock-with-correct-retirement-preserves-the-sampled-memory-invariant
                            (pin pins) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-active-reference-service-successor-obeys-the-same-source-memory-invariant-as-the-core-successor
                            (source (mv-nth 0 (s03-work-edge
                                                (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (rom (acl2::stories260k-fixed-rom))
                            (greedy (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy)))
                            (shadow (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty)))
                            (dirty (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty)))
                            (marks (acl2::s03-reference-clock-scratch-marks (acl2::stories260k-fixed-rom) sampled marks))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
