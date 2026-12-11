(in-package "SV")
(include-book "source-head-seeded-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-reference-score-stream"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "native-rom/native-rom" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-a-reference-mass-cannot-access-the-table-beyond-the-released-cutoff
  (equal (acl2::ts-mass best score (take 4096 table))
         (acl2::ts-mass best score table))
  :hints (("Goal"
           :in-theory (enable acl2::ts-mass acl2::nth-of-take)))))

(local (defthm s03-the-reference-mass-list-uses-only-the-first-4096-entries
  (equal (acl2::ts-masses scores best (take 4096 table))
         (acl2::ts-masses scores best table))
  :hints (("Goal" :induct (acl2::ts-masses scores best table)
           :in-theory (enable acl2::ts-masses)))))

(local (defthmd s03-the-released-sampling-ROM-selects-the-same-reference-sample
  (equal (acl2::ts-sample scores acl2::*s03-source-sampling-image* generator)
         (acl2::ts-sample scores (caar (acl2::tp-get :exp (acl2::stories260k-fixed-rom))) generator))
  :hints (("Goal"
           :use (acl2::stories260k-fit03-source-sampling-image-matches-the-reference
                 (:instance s03-the-reference-mass-list-uses-only-the-first-4096-entries
                            (table (caar (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))
                            (best (acl2::ts-maximum scores))))
           :in-theory (union-theories '(acl2::ts-sample acl2::stories260k-fixed-rom)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-released-physical-head-with-the-fresh-score-stream-commits-the-reference-token-and-generator
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (before-norm (acl2::s03-fresh-model-before-final-normalization rom full-tape))
       (logit-ram (acl2::tp-run-plan (take 6 (acl2::tp-head (1- (len full-tape)))) before-norm rom full-tape))
       (measured (s03-sampler-contact-history head prior common))
       ((mv & & head-released) (s03-run-measured-head-score-clocks head prior common))
       (prepared (s03-service-state-after-pins head prior common))
       (entry (s03-service-sampler-state prior))
       (generator (list (nth 13 entry) (nth 14 entry)))
       (sample (acl2::ts-fresh-sample rom full-tape generator))
       (sampling-run (append sampling (list last-pins)))
       (at-commit (s03-service-state-after-pins (append head sampling) prior common))
       (after (s03-service-state-after-pins (append head sampling-run) prior common))
       (env (s03-source-edge-environment at-commit last-pins common))
       ((mv & pre post) (s03-work-edge env))
       (tape-ports (s03-measured-tape-primitive-inputs pre))
       (length (svex-env-lookup "length" pre))
       (read (svex-env-lookup "re" tape-ports))
       (pos (svex-env-lookup "pos" tape-ports)))
    (implies (and (equal (len head) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) head-released
                  (equal (car entry) 0) (s03-local-sampler-generator-defined-p entry)
                  (s03-measured-score-stream-matches-logits-p measured 512 logit-ram rom full-tape)
                  (equal (len sampling) 3137)
                  (s03-released-uncleared-sampling-pin-prefix-p sampling-run prepared common)
                  (bitp (car last-pins)) (bitp (cadr last-pins)) (unsigned-byte-p 11 probe)
                  (unsigned-byte-p 8 length) (equal length (len full-tape))
                  (bitp read) (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (and (equal (s03-measured-paths '("winner" "done") (mv-nth 1 (s03-source-edge env)))
                  (list (car sample) 1))
           (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* post)))
                  (if (equal probe (len full-tape)) (car sample)
                    (s260-physical-tape-word probe (svex-env-lookup "ram" tape-ports))))
           (equal (s03-saved-seed-and-generator after)
                  (append (list (nth 11 entry) (nth 12 entry)) (cadr sample))))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-head-and-sampler-commit-use-the-seed-and-generator-words-at-head-entry
                 (:instance stories260k-fit03-the-measured-score-write-stream-with-the-reference-row-values-is-the-signed-reference-vector
                            (controls (s03-sampler-contact-history head prior (s260-source-configuration)))
                            (remaining 512) (rom (acl2::stories260k-fixed-rom)) (tape full-tape)
                            (ram (acl2::tp-run-plan (take 6 (acl2::tp-head (1- (len full-tape))))
                                       (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) full-tape)
                                       (acl2::stories260k-fixed-rom) full-tape)))
                 (:instance s03-the-released-sampling-ROM-selects-the-same-reference-sample
                            (scores (s03-signed-score-words
                                      (s03-sampler-observed-write-scores
                                        (s03-sampler-contact-history head prior (s260-source-configuration)))))
                            (generator (list (nth 13 (s03-service-sampler-state prior))
                                             (nth 14 (s03-service-sampler-state prior)))))
                 (:instance acl2::stories260k-fit03-the-fresh-sample-uses-all-512-logits-from-the-staged-reference-head
                            (rom (acl2::stories260k-fixed-rom)) (tape full-tape)
                            (rng (list (nth 13 (s03-service-sampler-state prior))
                                       (nth 14 (s03-service-sampler-state prior))))))
           :in-theory (union-theories '((:e natp)) (theory 'minimal-theory))))
  :rule-classes nil)
