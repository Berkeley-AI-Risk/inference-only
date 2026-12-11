(in-package "SV")
(include-book "source-head-normalized-sample-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-terminal-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-terminal-winner-vector-reads-the-physical-winner
  (implies (equal (s03-measured-paths '("winner" "done") pre) (list winner done))
    (equal (s260-pin "winner" pre) winner))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin car-cons) (svex-env-lookup))))))

(defthm stories260k-fit03-the-matching-head-and-sampling-history-derives-the-fresh-terminal-cdf-selection
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (tape (acl2::tp-get :tape sampled))
       (rng (acl2::tp-get :rng sampled))
       (before-norm (acl2::s03-fresh-model-before-final-normalization rom tape))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 (1- (len tape))) before-norm rom tape))
       ((mv & & head-released) (s03-run-measured-head-score-clocks head prior common))
       (prepared (s03-service-state-after-pins head prior common))
       (entry (s03-service-sampler-state prior))
       (at-commit (s03-service-state-after-pins (append head sampling) prior common))
       (env (s03-source-edge-environment at-commit last-pins common))
       ((mv & pre &) (s03-work-edge env))
       (tape-ports (s03-measured-tape-primitive-inputs pre))
       (length (svex-env-lookup "length" pre))
       (read (svex-env-lookup "re" tape-ports))
       (pos (svex-env-lookup "pos" tape-ports))
       (prefix (acl2::tp-get :prefix sampled))
       (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (selected (acl2::tp-get :selected sampled)))
    (implies (and (true-listp head) (equal (len head) 266240) head-released
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (equal (car entry) 0) (s03-local-sampler-generator-defined-p entry)
                  (equal rng (list (nth 13 entry) (nth 14 entry)))
                  (s03-physical-normalization-matches-reference-p prior normalized tape)
                  (equal (len sampling) 3137)
                  (s03-released-uncleared-sampling-pin-prefix-p (append sampling (list last-pins))
                                                              prepared common)
                  (bitp (car last-pins)) (bitp (cadr last-pins))
                  (unsigned-byte-p 8 length) (equal length (len tape))
                  (bitp read) (implies (equal read 1) (unsigned-byte-p 7 pos))
                  (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 9)
                  (equal (s260-pin '("sampler" . "row") pre) 511))
      (equal (car (acl2::ts-fresh-sample rom tape rng))
             (if (acl2::ts-cdf-cross-p prefix mass target) 511 selected))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-physical-head-and-sampler-commit-the-fresh-sample-from-matching-final-normalization
                            (full-tape (acl2::tp-get :tape sampled)) (probe 0))
                 (:instance s03-live-cdf-clock-reports-done-only-on-row-511-and-selects-the-interval-token
                            (env (s03-source-edge-environment
                                  (s03-service-state-after-pins (append head sampling) prior (s260-source-configuration))
                                  last-pins (s260-source-configuration))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("winner" "done"))
                            (env (s03-source-edge-environment
                                  (s03-service-state-after-pins (append head sampling) prior (s260-source-configuration))
                                  last-pins (s260-source-configuration))))
                 (:instance s03-the-terminal-winner-vector-reads-the-physical-winner
                            (pre (mv-nth 1 (s03-work-edge
                                            (s03-source-edge-environment
                                             (s03-service-state-after-pins (append head sampling) prior (s260-source-configuration))
                                             last-pins (s260-source-configuration)))))
                            (winner (car (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom)
                                          (acl2::tp-get :tape sampled) (acl2::tp-get :rng sampled))))
                            (done 1)))
           :in-theory (union-theories '(s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts
                                        s03-cdf-physical-fields-match-reference-p
                                        car-cons (:e unsigned-byte-p) (:e s03-known-measured-paths-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
