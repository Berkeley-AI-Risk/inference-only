(in-package "SV")
(include-book "source-sampler-score-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-configured-source-clock-advances-the-sampler-with-its-actual-measured-inputs
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common)))
    (equal (s03-service-sampler-state next)
           (s03-sampler-local-clock (s03-service-sampler-state prior)
             (s03-measured-paths *s03-sampler-service-paths* pre) acl2::*s03-packed-sampling-image*)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-state-history-is-generated-by-the-measured-sampler-inputs
                            (pins (list pins))))
           :expand ((s03-sampler-saved-state-history (list pins) prior common)
                    (s03-sampler-contact-history (list pins) prior common)
                    (:free (saved) (s03-sampler-saved-state-history nil saved common))
                    (:free (saved) (s03-sampler-contact-history nil saved common))
                    (:free (input saved) (s03-sampler-local-state-history (list input) saved))
                    (:free (saved) (s03-sampler-local-state-history nil saved)))
           :in-theory (union-theories '(endp (:e consp) car-cons cdr-cons cons-equal
                                        (:e s03-sampler-saved-state-history) (:e s03-sampler-contact-history)
                                        (:e s03-sampler-local-state-history))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-physical-idle-sampler-with-both-writes-disabled-preserves-all-its-saved-words
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       (saved (s03-service-sampler-state prior)))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                  (equal (svex-env-lookup "rst_n" pre) 1) (equal (svex-env-lookup "clear" pre) 0)
                  (equal (svex-env-lookup "seed_write" pre) 0) (equal (svex-env-lookup "score_write" pre) 0))
      (equal (s03-service-sampler-state next) saved)))
  :hints (("Goal"
           :use (s03-a-configured-source-clock-advances-the-sampler-with-its-actual-measured-inputs
                 (:instance s03-released-idle-sampler-with-no-writes-holds-all-saved-registers
                            (saved (s03-service-sampler-state prior)) (rom acl2::*s03-packed-sampling-image*)
                            (seed (svex-env-lookup "pending_seed" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (index (svex-env-lookup "score_index" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (score (svex-env-lookup "score" (mv-nth 1 (s03-configured-source-edge prior pins common))))))
           :in-theory (union-theories '(s03-measured-paths (:e svar) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
