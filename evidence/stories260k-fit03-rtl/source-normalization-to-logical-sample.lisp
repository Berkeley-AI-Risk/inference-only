(in-package "SV")
(include-book "source-final-normalization-head-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-cursor-from-working-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-to-logical-sample"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-final-normalization-head-and-sampling-extend-the-matching-logical-tape-by-the-fresh-sample
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (pos (1- (len tape)))
       (entry (list 1 0 90 0 lane 0 0 0 pos pos))
       (head-entry (s03-service-state-after-pins normalization prior common))
       ((mv & & head-released) (s03-run-measured-head-score-clocks head head-entry common))
       (prepared (s03-service-state-after-pins head head-entry common))
       (sampler (s03-service-sampler-state prior))
       (sample (acl2::ts-fresh-sample rom tape (list (nth 13 sampler) (nth 14 sampler))))
       (boundary (s03-service-state-after-pins sampling prepared common))
       ((mv next pre &) (s03-trained-work-edge boundary last-pins))
       (ports (s03-measured-tape-primitive-inputs pre))
       (read (svex-env-lookup "re" ports)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (s03-saved-tape-matches-logical-tape-p tape prior)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp normalization) (acl2::tp-pins-p normalization) (equal (len normalization) 10384)
                  (s03-released-uncancelled-core-pin-prefix-p normalization prior common)
                  (s03-before-head-each-core-clock-is-busy-p normalization prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0)
                  (s03-local-sampler-generator-defined-p sampler)
                  (true-listp head) (acl2::tp-pins-p head) (equal (len head) 266240) head-released
                  (acl2::tp-pins-p sampling) (equal (len sampling) 3137)
                  (s03-released-uncleared-sampling-pin-prefix-p (append sampling (list last-pins)) prepared common)
                  (bitp (car last-pins)) (bitp (cadr last-pins))
                  (equal (svex-env-lookup "length" pre) (len tape)) (bitp read)
                  (implies (equal read 1) (unsigned-byte-p 7 (svex-env-lookup "pos" ports))))
      (and (s03-saved-tape-matches-logical-tape-p (append tape (list (car sample))) next)
           (equal (s03-saved-seed-and-generator next)
                  (append (list (nth 11 sampler) (nth 12 sampler)) (cadr sample))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-final-normalization-phase-computes-the-fresh-reference-input-to-the-physical-head
                            (pins normalization) (pos (1- (len tape))))
                 (:instance stories260k-fit03-the-final-normalization-handoff-starts-the-head-at-row-zero-with-no-saved-fault
                            (prior (s03-service-state-after-pins normalization prior (s260-source-configuration)))
                            (pos (1- (len tape))))
                 (:instance stories260k-fit03-any-released-uncancelled-history-of-active-pre-head-clocks-preserves-the-idle-sampler-and-seed
                            (pins normalization) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-binary-released-pre-head-history-keeps-the-logical-tape-in-the-physical-tape-ram
                            (pins normalization))
                 (:instance stories260k-fit03-from-the-matching-normalized-bank-the-complete-head-and-sampler-append-the-fresh-sample-to-the-logical-tape
                            (prior (s03-service-state-after-pins normalization prior (s260-source-configuration)))))
           :in-theory (union-theories '(s03-completed-final-normalization) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
