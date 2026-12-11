(in-package "SV")
(include-book "source-head-and-sampler-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-physical-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-released-logit-head-and-sampler-retain-the-reference-samples-generator-successor
  (b* ((common (s260-source-configuration))
       ((mv & & released) (s03-run-measured-head-score-clocks head prior common))
       (prepared (s03-service-state-after-pins head prior common))
       (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history head prior common)))
       (saved (s03-service-sampler-state prepared))
       (result (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                               (list (nth 13 saved) (nth 14 saved))))
       (after (s03-service-state-after-pins (append head sampling) prior common)))
    (implies (and (equal (len head) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) released
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (s03-score-words-p scores)
                  (s03-local-sampler-generator-defined-p saved)
                  (equal (len sampling) 3138)
                  (s03-released-uncleared-sampling-pin-prefix-p sampling prepared common))
      (equal (s03-saved-seed-and-generator after)
             (append (list (nth 11 saved) (nth 12 saved)) (cadr result)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-complete-released-logit-head-parks-the-core-and-prepares-the-observed-scores
                            (pins head) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-prepared-released-source-sampler-advances-the-physical-generator-exactly-on-commit
                            (pins sampling) (prior (s03-service-state-after-pins head prior (s260-source-configuration)))
                            (common (s260-source-configuration))
                            (scores (s03-sampler-observed-write-scores
                                     (s03-sampler-contact-history head prior (s260-source-configuration))))))
           :in-theory (union-theories '(s03-configured-source-state-evaluation-joins-at-the-boundary-between-two-pin-histories
                                        s03-local-sampler-generator-defined-p acl2::ts-sample car-cons cdr-cons (:e <))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
