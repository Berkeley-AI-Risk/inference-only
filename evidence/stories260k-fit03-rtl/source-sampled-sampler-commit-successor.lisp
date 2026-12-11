(in-package "SV")
(include-book "source-sampled-sampler-related-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-commit-parks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-parser-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-tape-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-generator-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-uart"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-terminal-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/len" :dir :system))

(local (defthmd s03-the-typed-final-cdf-contacts-supply-the-reference-commit-arguments
  (implies (and (s03-cdf-physical-fields-match-reference-p pre sampled)
                (equal (s260-pin '("sampler" . "row") pre) 511))
    (and (equal (acl2::tp-get :phase sampled) :cross)
         (equal (acl2::tp-get :row sampled) 511)
         (natp (acl2::tp-get :prefix sampled)) (integerp (acl2::tp-get :row-data sampled))
         (natp (acl2::tp-get :target sampled)) (natp (acl2::tp-get :selected sampled))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p
                                        unsigned-byte-p integer-range-p natp)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-length-of-the-tape-extended-by-one-token-is-one-more
  (equal (len (append tape (list token))) (1+ (len tape)))
  :hints (("Goal" :in-theory (enable acl2::len-of-append) :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom 'acl2::*s14-trained-rom*)
       (env `(s03-source-edge-environment prior pins ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,work))
       (next `(mv-nth 0 ,work))
       (observer '(s03-observe-sampled-source-edge prior pins edge ghost))
       (ob-source `(mv-nth 0 ,observer))
       (ref `(mv-nth 0 (acl2::ts-cycle pins edge ,rom sampled)))
       (after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                   (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (tape '(acl2::tp-get :tape sampled))
       (seed '(acl2::tp-get :seed sampled))
       (rng '(acl2::tp-get :rng sampled))
       (choice '(if (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled)
                       (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled))
                      511 (acl2::tp-get :selected sampled)))
       (base `((equal (car pins) 1) (bitp (cadr pins)) (true-listp ,tape)
               (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))))
       (ref-goals `((equal (acl2::tp-get :phase ,ref) nil)
                    (equal (acl2::tp-get :partial ,ref) nil)
                    (equal (acl2::tp-get :wait ,ref) 0)
                    (equal (acl2::tp-get :cached ,ref) (len ,tape))
                    (equal (acl2::tp-get :tape ,ref) (append ,tape (list ,choice)))
                    (equal (acl2::tp-get :seed ,ref) ,seed)
                    (equal (acl2::tp-get :rng ,ref) (acl2::ts-advance ,rng))))
       (command `((s03-service-command-state-matches-reference-p ,next ,ref)
                  (s03-saved-parser-fields-defined-p ,next)
                  (equal (nth 0 (s03-saved-parser-and-counters ,next)) 0)
                  (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,next)))))
    `(progn
       (local (defthmd s03-the-related-refinement-state-identifies-the-exact-reference-terminal-successor
         (implies (and ,@base) (and ,@ref-goals))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                        (:instance s03-the-typed-final-cdf-contacts-supply-the-reference-commit-arguments (pre ,pre))
                        (:instance acl2::s03-the-released-reference-terminal-pin-clock-starts-the-token-frame-and-saves-the-new-state
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::sampled sampled)))
                  :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-terminal-sampler-command-fields-agree-with-the-reference-successor
         (implies (and ,@base ,@ref-goals) (and ,@command))
         :hints (("Goal"
                  :use (stories260k-fit03-the-released-terminal-reply-starts-with-a-fresh-parser-and-the-extended-tape-counters
                        (:instance stories260k-fit03-a-related-last-crossing-leaves-the-physical-tape-equal-to-the-reference-successor
                                   (rom ,rom))
                        stories260k-fit03-the-related-terminal-sampler-clock-saves-the-exact-advanced-generator-and-retains-its-configured-seed
                        (:instance s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                                   (rom ,rom) (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (common ,common))
                        (:instance s03-the-length-of-the-tape-extended-by-one-token-is-one-more
                                   (tape ,tape) (token ,choice)))
                  :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p
                                               s03-service-command-state-matches-reference-p
                                               nfix (:type-prescription len) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-sampled-commit-starts-a-matching-reply-with-parked-engines-and-command-state
         (implies (and ,@base)
           (and (s03-service-command-state-matches-reference-p ,ob-source ,ref)
                (s03-saved-parser-fields-defined-p ,ob-source)
                (equal (nth 0 (s03-saved-parser-and-counters ,ob-source)) 0)
                (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,ob-source))
                (s03-saved-transmit-state-matches-reference-p ,ob-source ,after (acl2::tp-get :tx ,ref))
                (equal (mv-nth 2 ,observer) nil)
                (s03-physical-core-engines-are-parked-p ,ob-source)
                (s03-typed-sampler-registers-p (s03-service-sampler-state ,ob-source))
                (equal (car (s03-service-sampler-state ,ob-source)) 0)))
         :hints (("Goal"
                  :use (s03-the-related-refinement-state-identifies-the-exact-reference-terminal-successor
                        s03-the-terminal-sampler-command-fields-agree-with-the-reference-successor
                        stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                        stories260k-fit03-the-related-sampler-commit-clock-releases-the-sampler-and-keeps-the-three-core-engines-parked
                        (:instance stories260k-fit03-a-related-terminal-crossing-starts-the-correct-uart-reply-even-when-wait-is-irrelevant
                                   (rom ,rom))
                        (:instance stories260k-fit03-the-related-terminal-sampler-pin-emits-the-exact-ordered-effects-and-releases-ownership
                                   (rom ,rom))
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                  :in-theory (union-theories '(s03-related-active-sampler-state-p s03-trained-work-edge)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
