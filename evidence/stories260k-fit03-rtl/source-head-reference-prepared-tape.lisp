(in-package "SV")
(include-book "source-head-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-complete-score-stream"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-reference-score-stream"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-generator-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-equal-generator-words-carry-the-defined-generator-state-across-the-head
  (implies (and (equal (s03-local-sampler-generator after) (s03-local-sampler-generator before))
                (s03-local-sampler-generator-defined-p before))
    (and (s03-local-sampler-generator-defined-p after)
         (unsigned-byte-p 64 (nth 13 after)) (unsigned-byte-p 64 (nth 14 after))))
  :hints (("Goal" :in-theory (union-theories '(s03-local-sampler-generator s03-local-sampler-generator-defined-p
                                             cons-equal car-cons cdr-cons)
                                            (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-complete-released-physical-head-prepares-fresh-reference-scores-and-retains-the-logical-tape
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape))
       (expected (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape))
       ((mv & & released) (s03-run-measured-head-score-clocks head prior common))
       (after (s03-service-state-after-pins head prior common))
       (entry (s03-service-sampler-state prior))
       (prepared (s03-service-sampler-state after))
       (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history head prior common))))
    (implies (and (true-listp head) (equal (len head) 266240) (acl2::tp-pins-p head)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) released
                  (equal (car entry) 0) (s03-local-sampler-generator-defined-p entry)
                  (s03-physical-normalization-matches-reference-p prior normalized tape)
                  (<= (len tape) 128) (s03-saved-tape-matches-logical-tape-p tape prior))
      (and (equal (car (s03-head-saved-cursor after)) 0)
           (s03-local-sampling-entry-p scores prepared)
           (s03-local-sampler-generator-defined-p prepared)
           (equal (s03-local-sampler-generator prepared) (s03-local-sampler-generator entry))
           (equal (s03-signed-score-words scores) (acl2::ts-read-logits 512 expected rom tape))
           (s03-saved-tape-matches-logical-tape-p tape after))))
  :hints (("Goal"
           :use (stories260k-fit03-the-complete-released-physical-head-emits-the-fresh-reference-score-stream
                 (:instance stories260k-fit03-the-measured-score-write-stream-with-the-reference-row-values-is-the-signed-reference-vector
                            (remaining 512) (rom (acl2::stories260k-fixed-rom))
                            (controls (s03-sampler-contact-history head prior (s260-source-configuration)))
                            (ram (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-the-complete-released-logit-head-preserves-its-defined-entry-generator-words
                            (pins head) (common (s260-source-configuration)))
                 (:instance s03-equal-generator-words-carry-the-defined-generator-state-across-the-head
                            (before (s03-service-sampler-state prior))
                            (after (s03-service-sampler-state (s03-service-state-after-pins head prior (s260-source-configuration)))))
                 (:instance stories260k-fit03-the-complete-released-logit-head-parks-the-core-and-prepares-the-observed-scores
                            (pins head) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-binary-released-head-prefix-preserves-agreement-with-the-logical-tape
                            (pins head)))
           :in-theory (union-theories '((:e s03-head-live-cursor-p) (:e s03-head-clocks-left)
                                        (:e <) (:e equal) (:e natp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
