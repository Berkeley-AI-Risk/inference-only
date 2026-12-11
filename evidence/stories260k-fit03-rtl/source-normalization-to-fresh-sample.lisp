(in-package "SV")
(include-book "source-final-normalization-head-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-cursor-from-working-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-normalized-sample-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-sampler-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-a-released-physical-normalization-head-and-sampler-commit-the-fresh-reference-sample-from-the-matching-activation-bank
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (entry (list 1 0 90 0 lane 0 0 0 pos pos))
       (head-entry (s03-service-state-after-pins normalization prior common))
       ((mv & & head-released) (s03-run-measured-head-score-clocks head head-entry common))
       (prepared (s03-service-state-after-pins head head-entry common))
       (sampler (s03-service-sampler-state prior))
       (sample (acl2::ts-fresh-sample rom tape (list (nth 13 sampler) (nth 14 sampler))))
       (sampling-run (append sampling (list last-pins)))
       (at-commit (s03-service-state-after-pins (append head sampling) head-entry common))
       (after (s03-service-state-after-pins (append head sampling-run) head-entry common))
       (env (s03-source-edge-environment at-commit last-pins common))
       ((mv & pre post) (s03-work-edge env))
       (tape-ports (s03-measured-tape-primitive-inputs pre))
       (length (svex-env-lookup "length" pre))
       (read (svex-env-lookup "re" tape-ports))
       (tape-position (svex-env-lookup "pos" tape-ports)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp normalization) (equal (len normalization) 10384)
                  (s03-released-uncancelled-core-pin-prefix-p normalization prior common)
                  (s03-before-head-each-core-clock-is-busy-p normalization prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0)
                  (s03-local-sampler-generator-defined-p sampler)
                  (true-listp head) (equal (len head) 266240) head-released
                  (equal (len sampling) 3137)
                  (s03-released-uncleared-sampling-pin-prefix-p sampling-run prepared common)
                  (bitp (car last-pins)) (bitp (cadr last-pins)) (unsigned-byte-p 11 probe)
                  (unsigned-byte-p 8 length) (equal length (len tape))
                  (bitp read) (implies (equal read 1) (unsigned-byte-p 7 tape-position)))
      (and (equal (s03-measured-paths '("winner" "done") (mv-nth 1 (s03-source-edge env)))
                  (list (car sample) 1))
           (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* post)))
                  (if (equal probe (len tape)) (car sample)
                    (s260-physical-tape-word probe (svex-env-lookup "ram" tape-ports))))
           (equal (s03-saved-seed-and-generator after)
                  (append (list (nth 11 sampler) (nth 12 sampler)) (cadr sample))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-final-normalization-phase-computes-the-fresh-reference-input-to-the-physical-head
                            (pins normalization))
                 (:instance stories260k-fit03-the-final-normalization-handoff-starts-the-head-at-row-zero-with-no-saved-fault
                            (prior (s03-service-state-after-pins normalization prior (s260-source-configuration))))
                 (:instance stories260k-fit03-any-released-uncancelled-history-of-active-pre-head-clocks-preserves-the-idle-sampler-and-seed
                            (pins normalization) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-released-physical-head-and-sampler-commit-the-fresh-sample-from-matching-final-normalization
                            (full-tape tape)
                            (prior (s03-service-state-after-pins normalization prior (s260-source-configuration)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-completed-final-normalization) (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
