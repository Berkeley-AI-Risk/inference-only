(in-package "SV")
(include-book "source-sampled-released-head-sampler-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-numeric-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-generator-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-generator-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (head '(append clear macs))
       (tape '(acl2::tp-get :tape sampled))
       (normalized `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram ,rom ,tape))
       (controls `(s03-sampler-contact-history ,head prior ,common))
       (scores `(s03-sampler-observed-write-scores ,controls))
       (before '(s03-service-sampler-state prior))
       (after `(s03-service-sampler-state (s03-service-state-after-pins ,head prior ,common)))
       (mac-entry `(acl2::s03-sampled-reference-after-pins clear edge ,rom sampled))
       (ref-end `(acl2::s03-sampled-reference-after-pins ,head edge ,rom sampled))
       (ref-vector `(acl2::s03-reference-final-head-score-vector ,rom pos (acl2::tp-get :ram sampled) ,tape))
       (base `((natp edge) (true-listp clear) (true-listp macs)
               (equal (len clear) 4096) (equal (len macs) 262144)
               (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
               (equal (s03-core-saved-fault prior) 0)
               (mv-nth 2 (s03-run-measured-head-score-clocks ,head prior ,common))
               (equal (car ,before) 0)
               (s03-physical-normalization-matches-reference-p prior ,normalized ,tape)
               (acl2::s03-reference-logit-clear-pin-state-p ,rom pos sampled)
               (equal (acl2::tp-get :index sampled) 0) (equal (acl2::tp-get :age sampled) 0)
               (equal (acl2::tp-get :ram sampled) ,normalized)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled)
               (s03-local-sampler-generator-defined-p ,before)
               (equal (acl2::tp-get :rng sampled) (list (nth 13 ,before) (nth 14 ,before)))
               (acl2::s03-reference-logit-vector-fits-signed-words-p ,ref-vector))))
    `(progn
       (local (defthmd s03-the-physical-and-reference-head-preserve-the-shared-entry-generator
         (implies (and ,@base)
           (and (unsigned-byte-p 64 (nth 13 ,after)) (unsigned-byte-p 64 (nth 14 ,after))
                (equal (acl2::tp-get :rng ,ref-end) (list (nth 13 ,after) (nth 14 ,after)))))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-complete-released-physical-head-emits-the-fresh-reference-score-stream
                                   (head ,head) (tape ,tape))
                        (:instance stories260k-fit03-the-measured-score-write-stream-with-the-reference-row-values-is-the-signed-reference-vector
                                   (controls ,controls) (remaining 512) (rom ,rom) (tape ,tape)
                                   (ram (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram ,rom ,tape)))
                        (:instance stories260k-fit03-the-complete-released-logit-head-preserves-its-defined-entry-generator-words
                                   (pins ,head) (common ,common))
                        (:instance acl2::s03-the-reference-release-condition-splits-at-any-history-boundary
                                   (acl2::prefix clear) (acl2::suffix macs) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled))
                        (:instance acl2::s03-released-reference-clear-pins-hold-the-tape-owner-seed-and-generator
                                   (acl2::field :rng) (acl2::pins clear) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos)
                                   (acl2::s sampled))
                        (:instance acl2::s03-the-actual-released-reference-head-clear-and-mac-pins-retire-the-staged-model-scores
                                   (acl2::s sampled) (acl2::rom ,rom) (acl2::pos pos) (acl2::edge edge)
                                   (acl2::clear clear) (acl2::macs macs))
                        (:instance acl2::s03-released-reference-mac-pins-hold-the-tape-owner-seed-and-generator
                                   (acl2::s ,mac-entry) (acl2::field :rng) (acl2::pins macs) (acl2::edge (+ edge 4096))
                                   (acl2::rom ,rom) (acl2::count 0) (acl2::scores ,ref-vector))
                        (:instance acl2::s03-reference-state-after-appended-pins-resumes-the-suffix-at-the-exact-boundary
                                   (acl2::s sampled) (acl2::rom ,rom) (acl2::edge edge)
                                   (acl2::prefix clear) (acl2::suffix macs)))
                  :in-theory (union-theories '(s03-local-sampler-generator s03-local-sampler-generator-defined-p
                                               acl2::s03-reference-logit-clear-pin-state-p acl2::s03-reference-logit-clear-clocks-left
                                               acl2::len-of-append acl2::true-listp-of-append car-cons cdr-cons cons-equal
                                               (:e nfix) (:e natp) (:e member-equal) (:e binary-+) (:e binary-*) (:e unary--) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-head-enters-a-numeric-sampler-related-at-the-same-seeded-generator
         (implies (and ,@base)
           (and (s03-sampler-numeric-registers-match-p ,after ,ref-end)
                (s03-sampled-numeric-timing-cut-ready-p ,after)
                (acl2::s03-reference-sampler-timing-ready-p ,ref-end)
                (equal (s03-saved-local-sampler-clock-budget ,after) 3138)
                (equal (acl2::s03-reference-sampler-clocks-left ,ref-end) 3138)))
         :hints (("Goal"
                  :use (s03-the-physical-and-reference-head-preserve-the-shared-entry-generator
                        stories260k-fit03-the-released-physical-and-reference-head-histories-establish-the-same-sampler-entry
                        (:instance stories260k-fit03-a-prepared-sampler-with-the-reference-scores-maximum-and-generator-starts-in-the-numeric-relation
                                   (scores ,scores) (saved ,after) (sampled ,ref-end)))
                  :in-theory (union-theories '(s03-local-sampling-entry-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
