(in-package "SV")
(include-book "source-head-reference-prepared-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-normalized-sample-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-logical-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-commit-work-clock-is-the-last-edge-of-the-head-and-sampler-history
  (b* ((common (s260-source-configuration))
       (prepared (s03-service-state-after-pins head prior common))
       (boundary (s03-service-state-after-pins sampling prepared common)))
    (and (equal (s03-service-state-after-pins (append head sampling) prior common) boundary)
         (equal (s03-service-state-after-pins (append head (append sampling (list last-pins))) prior common)
                (mv-nth 0 (s03-trained-work-edge boundary last-pins)))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins last-pins)
                            (prior (s03-service-state-after-pins sampling
                                     (s03-service-state-after-pins head prior (s260-source-configuration))
                                     (s260-source-configuration)))))
           :in-theory (e/d (s03-configured-source-state-evaluation-joins-at-the-boundary-between-two-pin-histories
                            s03-service-state-after-pins s03-trained-work-edge)
                           (s03-configured-source-edge s03-source-edge-environment s03-work-edge mv-nth))
           :do-not-induct t))))

(local (defthmd s03-a-legal-complete-tape-length-is-a-defined-eight-bit-commit-counter
  (implies (<= (len tape) 128) (unsigned-byte-p 8 (len tape)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-from-the-matching-normalized-bank-the-complete-head-and-sampler-append-the-fresh-sample-to-the-logical-tape
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (position (1- (len tape)))
       (reference (acl2::s03-fresh-model-before-final-normalization rom tape))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 position) reference rom tape))
       ((mv & & released) (s03-run-measured-head-score-clocks head prior common))
       (prepared (s03-service-state-after-pins head prior common))
       (entry (s03-service-sampler-state prior))
       (sample (acl2::ts-fresh-sample rom tape (list (nth 13 entry) (nth 14 entry))))
       (boundary (s03-service-state-after-pins sampling prepared common))
       ((mv next pre &) (s03-trained-work-edge boundary last-pins))
       (ports (s03-measured-tape-primitive-inputs pre))
       (read (svex-env-lookup "re" ports)))
    (implies (and (consp tape) (<= (len tape) 128)
                  (true-listp head) (equal (len head) 266240) (acl2::tp-pins-p head)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) released
                  (equal (car entry) 0) (s03-local-sampler-generator-defined-p entry)
                  (s03-physical-normalization-matches-reference-p prior normalized tape)
                  (s03-saved-tape-matches-logical-tape-p tape prior)
                  (acl2::tp-pins-p sampling) (equal (len sampling) 3137)
                  (s03-released-uncleared-sampling-pin-prefix-p (append sampling (list last-pins)) prepared common)
                  (bitp (car last-pins)) (bitp (cadr last-pins))
                  (equal (svex-env-lookup "length" pre) (len tape)) (bitp read)
                  (implies (equal read 1) (unsigned-byte-p 7 (svex-env-lookup "pos" ports))))
      (and (s03-saved-tape-matches-logical-tape-p (append tape (list (car sample))) next)
           (equal (s03-saved-seed-and-generator next)
                  (append (list (nth 11 entry) (nth 12 entry)) (cadr sample))))))
  :hints (("Goal"
           :use (s03-the-commit-work-clock-is-the-last-edge-of-the-head-and-sampler-history
                 s03-a-legal-complete-tape-length-is-a-defined-eight-bit-commit-counter
                 (:instance stories260k-fit03-the-complete-released-physical-head-prepares-fresh-reference-scores-and-retains-the-logical-tape
                            (pos (1- (len tape))) (ram (acl2::s03-fresh-model-before-final-normalization
                                                        (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-the-released-physical-head-and-sampler-commit-the-fresh-sample-from-matching-final-normalization
                            (full-tape tape) (probe 0))
                 (:instance stories260k-fit03-a-prepared-released-uncleared-sampling-run-drives-the-reference-winner-and-done
                            (common (s260-source-configuration)) (pins last-pins) (prefix sampling)
                            (prior (s03-service-state-after-pins head prior (s260-source-configuration)))
                            (scores (s03-sampler-observed-write-scores
                                     (s03-sampler-contact-history head prior (s260-source-configuration)))))
                 (:instance stories260k-fit03-a-complete-released-prepared-sample-extends-the-matching-logical-tape-and-advances-the-generator
                            (pins last-pins) (prefix sampling)
                            (prior (s03-service-state-after-pins head prior (s260-source-configuration)))
                            (scores (s03-sampler-observed-write-scores
                                     (s03-sampler-contact-history head prior (s260-source-configuration))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-prepared-sampler-reference-token s03-trained-work-edge s03-configured-source-edge
                                          (:e unsigned-byte-p) (:e equal) cons-equal car-cons cdr-cons)
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
