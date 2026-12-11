(in-package "SV")
(include-book "source-sampled-head-reentry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-finish-head-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-finish-a-reached-sampled-head-request (pins frame)
  (b* (((list prior edge ghost sampled & & & cursor) frame)
       ((mv clear macs after) (s03-split-sampled-head-pins pins prior edge ghost sampled)))
    (if (and (equal (len clear) 4096) (equal (len macs) 262144))
        (s03-finish-sampling-after-the-released-head after clear macs frame)
      (s03-finish-short-head-history pins prior edge ghost sampled cursor))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (sampled '(cadddr frame))
       (cursor '(cadddr (cddddr frame))) (dirty '(caddr (cddddr frame)))
       (tape `(acl2::tp-get :tape ,sampled))
       (head-split `(s03-split-sampled-head-pins pins ,prior ,edge ,ghost ,sampled))
       (clear `(mv-nth 0 ,head-split)) (macs `(mv-nth 1 ,head-split)) (suffix `(mv-nth 2 ,head-split))
       (fresh `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos)
                 (acl2::s03-fresh-model-before-final-normalization ,rom ,tape) ,rom ,tape))
       (base `((s03-sampled-pc98-handoff-ready-p frame pos tail marks)
               (s03-related-sampled-head-entry-p ,prior ,edge ,ghost ,sampled ,cursor pos actual-input-ram)
               (s03-physical-normalization-matches-reference-p ,prior ,fresh ,tape)
               (subsetp-equal ,dirty acl2::*m5d-head-writes*)
               (s03-saved-exponential-response-is-safe-p ,prior) (acl2::m5dp-token-list-p ,tape)
               (true-listp ,tape) (equal pos (1- (len ,tape))) (natp ,edge) (acl2::tp-pins-p pins))))
    `(defthmd stories260k-fit03-the-reached-pc98-request-matches-until-exhaustion-or-return-to-reusable-service
       (implies (and ,@base)
         (b* (((mv used rest next-tx) (s03-finish-a-reached-sampled-head-request pins frame)))
           (s03-sampled-service-prefix-p pins used rest ,prior ,edge ,ghost ,sampled next-tx ,rom)))
       :hints (("Goal"
                :cases ((equal (len ,clear) 4096) (equal (len ,macs) 262144))
                :use ((:instance stories260k-fit03-an-unfinished-head-history-exhausts-its-pins-or-resumes-from-the-actual-interruption
                                 (prior ,prior) (edge ,edge) (ghost ,ghost) (reference ,sampled) (cursor ,cursor) (ram actual-input-ram))
                      (:instance stories260k-fit03-from-a-complete-released-head-sampling-finishes-its-pins-or-returns-to-reusable-service
                                 (pins ,suffix) (clear ,clear) (macs ,macs))
                      (:instance stories260k-fit03-every-binary-head-history-matches-through-exhaustion-interruption-or-sampler-entry
                                 (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled) (cursor ,cursor) (ram actual-input-ram)))
                :in-theory (union-theories '(s03-finish-a-reached-sampled-head-request s03-split-sampled-head-pins
                                             mv-nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
