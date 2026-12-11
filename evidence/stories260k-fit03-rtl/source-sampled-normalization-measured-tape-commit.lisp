(in-package "SV")
(include-book "source-sampled-normalization-binary-tape-handoff"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-parser-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((common '(s260-source-configuration))
       (rom '(acl2::stories260k-fixed-rom))
       (tape '(acl2::tp-get :tape sampled))
       (rng '(acl2::tp-get :rng sampled))
       (sample `(acl2::ts-fresh-sample ,rom ,tape ,rng))
       (entry '(list 1 0 90 0 0 0 0 0 pos pos))
       (head-entry `(s03-service-state-after-pins normalization prior ,common))
       (prepared `(s03-service-state-after-pins head ,head-entry ,common))
       (sampler '(s03-service-sampler-state prior))
       (boundary `(s03-service-state-after-pins sampling ,prepared ,common))
       (post-sample `(mv-nth 0 (s03-trained-work-edge ,boundary last-pins)))
       (reference `(acl2::s03-sampled-reference-after-pins sampling sampling-edge ,rom sampling-state))
       (thread `(s03-run-active-sampler-command-history sampling ,prepared sampling-edge ,rom sampling-state cursor))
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
          (s03-active-sampler-command-history-state-p ,prepared sampling-edge sampling-state cursor)
          (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state ,prepared)) 3138)
          (equal (acl2::tp-get :tape sampling-state) ,tape)
          (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p sampling sampling-edge ,rom sampling-state)
          (equal (car last-pins) 1) (bitp (cadr last-pins))
          (not (acl2::s03-sampled-reference-receives-clear-p ,reference)))))
    `(defthmd stories260k-fit03-related-normalization-head-and-binary-sampling-with-reference-release-commit-the-fresh-tape-and-generator
       (implies (and ,@aligned ,@normalization-run ,@head-run ,@sample-run)
         (and (s03-saved-tape-matches-logical-tape-p (append ,tape (list (car ,sample))) ,post-sample)
              (equal (s03-saved-seed-and-generator ,post-sample)
                     (append (acl2::ts-initial (acl2::tp-get :seed sampled)) (cadr ,sample)))))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-the-released-3137-pin-sampler-prefix-reaches-the-terminal-coordinate-with-related-tape-and-cache-contacts
                                 (prior ,prepared) (prefix sampling) (pin last-pins) (rom ,rom)
                                 (edge sampling-edge) (sampled sampling-state))
                      (:instance s03-the-source-command-history-threads-the-actual-reference-after-pins
                                 (prior ,prepared) (pins sampling) (rom ,rom) (edge sampling-edge) (sampled sampling-state))
                      (:instance stories260k-fit03-the-related-uart-history-determines-physical-clear-without-a-completion-or-winner-premise
                                 (prior ,boundary) (reference ,reference) (pin last-pins) (cursor (cadddr ,thread)))
                      stories260k-fit03-a-related-binary-preterminal-sampling-history-derives-the-tape-length-for-the-fresh-seeded-commit)
                :in-theory (union-theories '(s03-active-sampler-command-history-state-p (:e bitp) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
