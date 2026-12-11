(in-package "SV")
(include-book "source-head-prepared-sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-prepared-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(defthmd s03-configured-source-state-evaluation-joins-at-the-boundary-between-two-pin-histories
  (equal (s03-service-state-after-pins (append a b) prior common)
         (s03-service-state-after-pins b (s03-service-state-after-pins a prior common) common))
  :hints (("Goal" :induct (s03-service-state-after-pins a prior common)
           :in-theory (disable s03-configured-source-edge))))

(defthm stories260k-fit03-the-released-logit-head-and-sampler-commit-the-sample-of-the-physically-observed-scores
  (b* ((common (s260-source-configuration))
       ((mv & & head-released) (s03-run-measured-head-score-clocks head prior common))
       (prepared (s03-service-state-after-pins head prior common))
       (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history head prior common)))
       (saved (s03-service-sampler-state prepared))
       (history (append sampling (list last-pins)))
       (before-commit (s03-service-state-after-pins (append head sampling) prior common))
       (env (s03-source-edge-environment before-commit last-pins common))
       ((mv & pre post) (s03-work-edge env))
       (tape (s03-measured-tape-primitive-inputs pre))
       (length (svex-env-lookup "length" pre))
       (read (svex-env-lookup "re" tape))
       (pos (svex-env-lookup "pos" tape))
       (token (car (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                                   (list (nth 13 saved) (nth 14 saved))))))
    (implies (and (equal (len head) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) head-released
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (s03-score-words-p scores)
                  (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved))
                  (equal (len sampling) 3137)
                  (s03-released-uncleared-sampling-pin-prefix-p history prepared common)
                  (bitp (car last-pins)) (bitp (cadr last-pins)) (unsigned-byte-p 11 probe)
                  (unsigned-byte-p 8 length) (bitp read)
                  (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (and (equal (s03-measured-paths '("winner" "done") (mv-nth 1 (s03-source-edge env)))
                  (list token 1))
           (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* post)))
                  (if (equal probe length) token
                    (s260-physical-tape-word probe (svex-env-lookup "ram" tape)))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-complete-released-logit-head-parks-the-core-and-prepares-the-observed-scores
                            (pins head) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-prepared-released-uncleared-sampling-run-commits-the-reference-token-to-the-physical-tape
                            (prior (s03-service-state-after-pins head prior (s260-source-configuration)))
                            (prefix sampling) (pins last-pins)
                            (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history head prior (s260-source-configuration)))))
                 (:instance stories260k-fit03-a-prepared-released-uncleared-sampling-run-drives-the-reference-winner-and-done
                            (prior (s03-service-state-after-pins head prior (s260-source-configuration)))
                            (common (s260-source-configuration)) (prefix sampling) (pins last-pins)
                            (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history head prior (s260-source-configuration))))))
           :in-theory (union-theories '(s03-configured-source-edge s03-configured-source-state-evaluation-joins-at-the-boundary-between-two-pin-histories)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
