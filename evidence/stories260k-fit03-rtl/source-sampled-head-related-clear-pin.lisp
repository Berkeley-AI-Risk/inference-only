(in-package "SV")
(include-book "source-sampled-head-clear-service-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-clear-pipeline-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-coordinate-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-valid-reference-clear-cursor-supplies-its-coordinate-widths-and-live-plan
  (implies (acl2::s03-reference-logit-clear-pin-state-p rom pos reference)
    (and (unsigned-byte-p 3 (acl2::tp-get :age reference))
         (unsigned-byte-p 9 (acl2::tp-get :index reference))
         (consp (acl2::tp-get :plan reference)) (not (acl2::tp-get :tx reference))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-reference-logit-clear-pin-state-p car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-canonical-clear-source-cursor-carries-a-live-head
  (implies (and (equal cursor (list 1 98 age row 0 0)) (unsigned-byte-p 3 age) (unsigned-byte-p 9 row))
    (s03-head-live-cursor-p cursor))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p) :do-not-induct t))))

(local (defthmd s03-a-quiet-released-head-observation-has-the-core-reset-and-cancel-released
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (s03-released-head-has-only-core-and-score-work-p pre)
      (s03-head-reset-released-and-not-cancelled-p pre)))
  :hints (("Goal"
           :use s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
           :in-theory (union-theories '(s03-released-head-has-only-core-and-score-work-p
                                        s03-head-reset-released-and-not-cancelled-p s03-measured-paths
                                        s03-head-contact s260-pin cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom '(acl2::stories260k-fixed-rom))
       (env `(s03-source-edge-environment prior pins ,common))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (age '(acl2::tp-get :age reference)) (row '(acl2::tp-get :index reference))
       (cycle `(acl2::ts-cycle pins edge ,rom reference))
       (base `((equal (car pins) 1) (bitp (cadr pins))
               (s03-synchronized-head-clocks-p (s03-head-saved-cursor prior) ,rom pos reference)
               (equal (s03-core-saved-fault prior) 0) (equal (car (s03-service-sampler-state prior)) 0)
               (s03-head-command-state-p prior reference tx-cursor)
               (acl2::s03-reference-logit-clear-pin-state-p ,rom pos reference)
               (not (acl2::s03-sampled-reference-receives-clear-p reference))
               (equal (car ghost) (acl2::tp-get :owner reference))
               (s03-clear-copy-latch-ready-p prior)
               (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
               (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))))
    `(defthmd stories260k-fit03-the-synchronized-clear-pin-matches-the-service-record-and-advances-the-ready-copy-latch
       (implies (and ,@base)
         (and (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 (s03-observe-sampled-source-edge prior pins edge ghost))
                                                (mv-nth 0 ,cycle) (mv-nth 1 ,cycle) (mv-nth 2 ,cycle))
              (s03-clear-copy-latch-ready-p ,next)))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-synchronized-head-budgets-identify-the-exact-physical-clear-and-mac-coordinates
                                 (cursor (s03-head-saved-cursor prior)) (rom ,rom))
                      (:instance s03-a-valid-reference-clear-cursor-supplies-its-coordinate-widths-and-live-plan (rom ,rom))
                      (:instance s03-the-canonical-clear-source-cursor-carries-a-live-head
                                 (cursor (s03-head-saved-cursor prior)) (age ,age) (row ,row))
                      (:instance stories260k-fit03-the-related-released-head-observer-has-only-core-and-score-side-effects-and-idle-uart
                                 (pin pins) (sampled reference))
                      (:instance s03-a-quiet-released-head-observation-has-the-core-reset-and-cancel-released (env ,env))
                      (:instance s03-a-released-configured-copy-clock-with-a-canonical-clear-cursor-exposes-the-actual-clear-state
                                 (common ,common) (age ,age) (row ,row))
                      (:instance stories260k-fit03-each-released-clear-clock-establishes-the-zero-copy-latch-before-retirement
                                 (common ,common) (age ,age) (row ,row))
                      stories260k-fit03-the-released-related-logit-clear-clock-matches-the-complete-sampled-service-record)
                :in-theory (theory 'minimal-theory)
                :do-not '(preprocess)
                :do-not-induct t)))))
