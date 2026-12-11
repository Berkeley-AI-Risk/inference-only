(in-package "SV")
(include-book "source-sampled-normalization-entry-to-sample"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-to-logical-sample"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-reference-prepared-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-terminal-tape-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-predecessor-of-one-more-than-an-integer-is-that-integer
  (implies (integerp n) (equal (1- (1+ n)) n))
  :hints (("Goal" :do-not-induct t))))

(local (defthmd s03-a-fitted-normalization-cursor-and-its-logical-tape-select-the-exact-final-position
  (let ((entry (list 1 0 90 0 0 0 0 0 pos pos)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks))
      (and (s14-progress-domain entry)
           (equal (1- (len (acl2::tp-get :tape sampled))) pos))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 90 0 0 0 0 0 pos pos)))
                 (:instance s03-the-predecessor-of-one-more-than-an-integer-is-that-integer (n pos)))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        nth len true-listp car-cons cdr-cons
                                        (:forward-chaining acl2::unsigned-byte-p-forward)
                                        (:e binary-+) (:e zp) (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom '(acl2::stories260k-fixed-rom))
       (tape '(acl2::tp-get :tape sampled))
       (rng '(acl2::tp-get :rng sampled))
       (fresh `(acl2::s03-fresh-model-before-final-normalization ,rom ,tape))
       (sample `(acl2::ts-fresh-sample ,rom ,tape ,rng))
       (entry '(list 1 0 90 0 0 0 0 0 pos pos))
       (head-entry `(s03-service-state-after-pins normalization prior ,common))
       (prepared `(s03-service-state-after-pins head ,head-entry ,common))
       (sampler '(s03-service-sampler-state prior))
       (boundary `(s03-service-state-after-pins sampling ,prepared ,common))
       (post-sample `(mv-nth 0 (s03-trained-work-edge ,boundary last-pins)))
       (pre `(mv-nth 1 (s03-trained-work-edge ,boundary last-pins)))
       (aligned
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (equal (s03-pre-head-saved-cursor prior) ,entry)
          (equal (len tail) 2) (subsetp-equal dirty acl2::*m5d-head-writes*)
          (s03-service-command-state-matches-reference-p prior sampled)
          (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
          (consp ,tape) (<= (len ,tape) 128) (acl2::m5dp-token-list-p ,tape)))
       (normalization-run
        `((s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
          (s03-typed-sampler-registers-p ,sampler) (equal (car ,sampler) 0)
          (true-listp normalization) (acl2::tp-pins-p normalization) (equal (len normalization) 10384)
          (s03-released-uncancelled-core-pin-prefix-p normalization prior ,common)
          (s03-before-head-each-core-clock-is-busy-p normalization prior ,common)))
       (head-run
        `((true-listp head) (acl2::tp-pins-p head) (equal (len head) 266240)
          (mv-nth 2 (s03-run-measured-head-score-clocks head ,head-entry ,common))))
       (sample-run
        `((acl2::tp-pins-p sampling) (equal (len sampling) 3137)
          (s03-released-uncleared-sampling-pin-prefix-p (append sampling (list last-pins)) ,prepared ,common)
          (bitp (car last-pins)) (bitp (cadr last-pins))
          (equal (svex-env-lookup "length" ,pre) (len ,tape))))
       (scores `(s03-sampler-observed-write-scores (s03-sampler-contact-history head ,head-entry ,common)))
       (prepared-facts
        `((s03-local-sampling-entry-p ,scores (s03-service-sampler-state ,prepared))
          (equal (car (s03-head-saved-cursor ,prepared)) 0))))
    `(progn
       (local (defthmd s03-the-related-source-final-normalization-run-prepares-the-fresh-score-bank
         (implies (and ,@aligned ,@normalization-run ,@head-run)
           (and ,@prepared-facts))
         :hints (("Goal"
                  :use ((:instance s03-a-fitted-normalization-cursor-and-its-logical-tape-select-the-exact-final-position
                                   (rom ,rom))
                        stories260k-fit03-the-reached-physical-final-normalization-entry-has-the-fresh-activation-bank
                        (:instance s03-aligned-command-state-gives-the-reference-seed-and-generator-directly-from-the-sampler
                                   (saved prior))
                        (:instance stories260k-fit03-the-released-final-normalization-phase-computes-the-fresh-reference-input-to-the-physical-head
                                   (pins normalization) (tape ,tape) (lane 0) (pos (1- (len ,tape))))
                        (:instance stories260k-fit03-the-final-normalization-handoff-starts-the-head-at-row-zero-with-no-saved-fault
                                   (prior ,head-entry) (pos (1- (len ,tape))))
                        (:instance stories260k-fit03-any-released-uncancelled-history-of-active-pre-head-clocks-preserves-the-idle-sampler-and-seed
                                   (pins normalization) (common ,common))
                        (:instance stories260k-fit03-a-binary-released-pre-head-history-keeps-the-logical-tape-in-the-physical-tape-ram
                                   (pins normalization) (tape ,tape))
                        (:instance stories260k-fit03-the-complete-released-physical-head-prepares-fresh-reference-scores-and-retains-the-logical-tape
                                   (prior ,head-entry) (tape ,tape) (ram ,fresh) (pos (1- (len ,tape)))))
                  :in-theory (union-theories '(s03-service-command-state-matches-reference-p s03-completed-final-normalization
                                               (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-related-final-normalization-and-released-sampling-append-the-fresh-token-to-the-logical-tape
         (implies (and ,@aligned ,@normalization-run ,@head-run ,@sample-run)
           (and (s03-saved-tape-matches-logical-tape-p (append ,tape (list (car ,sample))) ,post-sample)
                (equal (s03-saved-seed-and-generator ,post-sample)
                       (append (acl2::ts-initial (acl2::tp-get :seed sampled)) (cadr ,sample)))))
         :hints (("Goal"
                  :use (s03-the-related-source-final-normalization-run-prepares-the-fresh-score-bank
                        (:instance s03-a-fitted-normalization-cursor-and-its-logical-tape-select-the-exact-final-position
                                   (rom ,rom))
                        stories260k-fit03-the-reached-physical-final-normalization-entry-has-the-fresh-activation-bank
                        (:instance stories260k-fit03-an-actual-prepared-sampling-prefix-disables-tape-reads-at-its-next-clock
                                   (prior ,prepared) (prefix sampling) (pin last-pins) (scores ,scores))
                        (:instance s03-source-sampling-release-extends-through-the-final-edge
                                   (prior ,prepared) (prefix sampling) (pins last-pins) (common ,common))
                        (:instance s03-aligned-command-state-gives-the-reference-seed-and-generator-directly-from-the-sampler
                                   (saved prior))
                        (:instance stories260k-fit03-final-normalization-head-and-sampling-extend-the-matching-logical-tape-by-the-fresh-sample
                                   (tape ,tape) (lane 0)))
                  :in-theory (union-theories '(s03-trained-work-edge s03-service-command-state-matches-reference-p
                                               (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
