(in-package "SV")
(include-book "source-head-generator-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-sampler-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(local (defthmd s03-equal-generator-projections-retain-definedness-and-all-four-words
  (implies (equal (s03-local-sampler-generator a) (s03-local-sampler-generator b))
    (and (equal (s03-local-sampler-generator-defined-p a) (s03-local-sampler-generator-defined-p b))
         (equal (nth 11 a) (nth 11 b)) (equal (nth 12 a) (nth 12 b))
         (equal (nth 13 a) (nth 13 b)) (equal (nth 14 a) (nth 14 b))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-local-sampler-generator s03-local-sampler-generator-defined-p cons-equal)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-released-head-and-sampler-commit-use-the-seed-and-generator-words-at-head-entry
  (b* ((common (s260-source-configuration))
       ((mv & & head-released) (s03-run-measured-head-score-clocks head prior common))
       (prepared (s03-service-state-after-pins head prior common))
       (entry (s03-service-sampler-state prior))
       (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history head prior common)))
       (sampling-run (append sampling (list last-pins)))
       (at-commit (s03-service-state-after-pins (append head sampling) prior common))
       (after (s03-service-state-after-pins (append head sampling-run) prior common))
       (env (s03-source-edge-environment at-commit last-pins common))
       ((mv & pre post) (s03-work-edge env))
       (tape (s03-measured-tape-primitive-inputs pre))
       (length (svex-env-lookup "length" pre))
       (read (svex-env-lookup "re" tape))
       (pos (svex-env-lookup "pos" tape))
       (sample (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                               (list (nth 13 entry) (nth 14 entry)))))
    (implies (and (equal (len head) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) head-released
                  (equal (car entry) 0) (s03-local-sampler-generator-defined-p entry)
                  (s03-score-words-p scores) (equal (len sampling) 3137)
                  (s03-released-uncleared-sampling-pin-prefix-p sampling-run prepared common)
                  (bitp (car last-pins)) (bitp (cadr last-pins)) (unsigned-byte-p 11 probe)
                  (unsigned-byte-p 8 length) (bitp read)
                  (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (and (equal (s03-measured-paths '("winner" "done") (mv-nth 1 (s03-source-edge env)))
                  (list (car sample) 1))
           (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* post)))
                  (if (equal probe length) (car sample)
                    (s260-physical-tape-word probe (svex-env-lookup "ram" tape))))
           (equal (s03-saved-seed-and-generator after)
                  (append (list (nth 11 entry) (nth 12 entry)) (cadr sample))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-complete-released-logit-head-preserves-its-defined-entry-generator-words
                            (pins head) (common (s260-source-configuration)))
                 (:instance s03-equal-generator-projections-retain-definedness-and-all-four-words
                            (a (s03-service-sampler-state (s03-service-state-after-pins head prior (s260-source-configuration))))
                            (b (s03-service-sampler-state prior)))
                 stories260k-fit03-the-released-logit-head-and-sampler-commit-the-sample-of-the-physically-observed-scores
                 (:instance stories260k-fit03-the-released-logit-head-and-sampler-retain-the-reference-samples-generator-successor
                            (sampling (append sampling (list last-pins)))))
           :in-theory (union-theories '(s03-local-sampler-generator-defined-p acl2::len-of-append acl2::len-of-cons
                                        (:e len) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
