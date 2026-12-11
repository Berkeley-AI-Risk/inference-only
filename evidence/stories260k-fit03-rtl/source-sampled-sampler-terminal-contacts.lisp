(in-package "SV")
(include-book "source-sampled-sampler-numeric-cdf-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-parser-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-bus-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-related-length"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-core-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-terminal-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-transmitting-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-parked-tape-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-pending-seed-word-is-reconstructed-by-its-two-rails
  (equal (4vec (4vec->upper (s260-pin "pending_seed" pre))
               (4vec->lower (s260-pin "pending_seed" pre)))
         (s260-pin "pending_seed" pre))
  :hints (("Goal" :use ((:instance 4vec-elim (x (s260-pin "pending_seed" pre))))))))

(local (defthm s03-two-known-seed-words-plus-a-known-generator-are-four-words
  (implies (and (equal words (append seed rng))
                (equal seed (list (car seed) (cadr seed)))
                (s03-seed-word-tuple-defined-p words))
    (and (equal rng (list (caddr words) (cadddr words)))
         (unsigned-byte-p 64 (caddr words))
         (unsigned-byte-p 64 (cadddr words))))
  :hints (("Goal"
           :in-theory (enable s03-seed-word-tuple-defined-p true-listp len binary-append)
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-a-legal-inference-length-fits-the-physical-counter
  (implies (<= (len tape) 128)
    (unsigned-byte-p 8 (len tape)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (saved '(s03-service-sampler-state prior))
       (seed '(acl2::ts-initial (acl2::tp-get :seed sampled)))
       (rng '(acl2::tp-get :rng sampled))
       (pending `(s260-pin "pending_seed" ,pre))
       (upper `(4vec->upper ,pending))
       (lower `(4vec->lower ,pending))
       (base `((equal (car pins) 1)
               (s03-active-sampler-command-history-state-p prior edge sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget ,saved) 1)
               (s03-physical-core-engines-are-parked-p prior)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (s03-sampler-numeric-registers-match-p ,saved sampled)))
       (cdf `((s03-cdf-physical-fields-match-reference-p ,pre sampled)
              (equal (s260-pin '("sampler" . "phase") ,pre) 9)
              (equal (s260-pin '("sampler" . "row") ,pre) 511)
              (equal (car ,saved) 9)))
       (controls `((equal (s260-pin "rst_n" ,pre) 1)
                   (equal (s260-pin "clear" ,pre) 0)
                   (equal (s260-pin "seed_write" ,pre) 0)
                   (equal (s260-pin "score_write" ,pre) 0)
                   (equal (s260-pin "sample_busy" ,pre) 1)
                   (s260-binding-agrees-p *s03-parked-issue-busy-bindings* ,env))))
    `(progn
       (local (defthmd s03-a-related-one-clock-sampler-has-the-physical-last-cdf-row
         (implies (and ,@base)
           (and ,@cdf))
         :hints (("Goal"
                  :use ((:instance acl2::s03-the-reference-sampler-timing-budget-identifies-the-terminal-row
                                   (acl2::s sampled))
                        (:instance stories260k-fit03-related-numeric-registers-supply-the-cdf-operands-on-every-crossing
                                   (saved ,saved))
                        (:instance stories260k-fit03-related-saved-cdf-registers-give-the-exact-live-observer-operands
                                   (common ,common)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-saved-cdf-operands-match-p
                                               s03-cdf-physical-fields-match-reference-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-released-terminal-sampler-disables-restart-and-sample-bank-writes
         (implies (and ,@base (equal (car ,saved) 9))
           (and ,@controls))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-related-uart-history-determines-physical-clear-without-a-completion-or-winner-premise
                                   (pin pins) (reference sampled))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input (common ,common))
                        (:instance stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase (common ,common))
                        (:instance stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                                   (common ,common))
                        (:instance stories260k-fit03-active-sampler-and-idle-core-disable-restart-and-both-sampler-writes
                                   (common ,common))
                        (:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                                   (common ,common)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-measured-paths s260-pin
                                               s03-head-contact car-cons cdr-cons cons-equal
                                               (:e endp) (:e svar) (:e unsigned-byte-p) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-terminal-seed-vector-uses-the-physical-controls-and-saved-words
         (implies (and ,@base ,@controls ,@cdf)
           (and (equal (s03-measured-paths *s03-seed-contact-input-paths* ,pre)
                       (list 1 0 0 (4vec ,upper ,lower) 9 511 (car ,seed) (cadr ,seed) (car ,rng) (cadr ,rng)))
                (equal ,rng (list (car ,rng) (cadr ,rng)))
                (unsigned-byte-p 128 ,upper) (unsigned-byte-p 128 ,lower)
                (unsigned-byte-p 64 (car ,seed)) (unsigned-byte-p 64 (cadr ,seed))
                (unsigned-byte-p 64 (car ,rng)) (unsigned-byte-p 64 (cadr ,rng))))
         :hints (("Goal"
                  :use ((:instance s03-the-work-clock-measures-the-reference-seed-and-generator-from-the-related-saved-state
                                   (common ,common) (reference sampled))
                        (:instance s03-reference-initial-generator-is-a-pair-of-unsigned-64-bit-words
                                   (seed (acl2::tp-get :seed sampled)))
                        (:instance s03-two-known-seed-words-plus-a-known-generator-are-four-words
                                   (seed ,seed) (rng ,rng) (words (s03-saved-seed-and-generator prior)))
                        (:instance s03-the-measured-parser-winner-and-pending-seed-ports-have-their-declared-four-state-widths
                                   (env ,env))
                        (:instance s03-the-pending-seed-word-is-reconstructed-by-its-two-rails
                                   (pre ,pre)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p
                                               s03-service-command-state-matches-reference-p
                                               s03-measured-paths s260-pin binary-append
                                               car-cons cdr-cons (:e endp) (:e svar) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
         (implies (and ,@base)
           (and ,@cdf ,@controls
                (equal (s260-pin "core_busy" ,pre) 0)
                (equal (svex-env-lookup "re" (s03-measured-tape-primitive-inputs ,pre)) 0)
                (equal (svex-env-lookup "length" ,pre) (len (acl2::tp-get :tape sampled)))
                (s03-release-sampling-without-clear-p
                  (mv-nth 1 (s03-configured-source-edge prior pins ,common)))))
         :hints (("Goal"
                  :use (s03-a-related-one-clock-sampler-has-the-physical-last-cdf-row
                        s03-the-released-terminal-sampler-disables-restart-and-sample-bank-writes
                        (:instance s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero
                                   (env ,env))
                        (:instance stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                                   (common ,common))
                        (:instance stories260k-fit03-a-parked-core-disables-the-actual-tape-read-port-even-at-sampler-completion
                                   (env ,env))
                        (:instance stories260k-fit03-the-actual-tape-and-cache-length-contacts-read-the-related-reference-counts
                                   (reference sampled))
                        (:instance stories260k-fit03-the-related-uart-history-determines-physical-clear-without-a-completion-or-winner-premise
                                   (pin pins) (reference sampled)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-trained-work-edge
                                               s03-measured-paths s03-head-contact s260-pin
                                               car-cons cdr-cons (:e endp) (:e svar))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-the-related-terminal-sampler-pin-emits-the-exact-ordered-effects-and-releases-ownership
         (implies (and ,@base (equal (car ghost) (acl2::tp-get :owner sampled)))
           (and (equal (cadr (mv-nth 1 (s03-observe-sampled-source-edge prior pins edge ghost)))
                       (mv-nth 1 (acl2::ts-cycle pins edge rom sampled)))
                (equal (mv-nth 2 (s03-observe-sampled-source-edge prior pins edge ghost)) nil)))
         :hints (("Goal"
                  :use (s03-a-related-one-clock-sampler-has-the-physical-last-cdf-row
                        s03-the-released-terminal-sampler-disables-restart-and-sample-bank-writes
                        s03-the-terminal-seed-vector-uses-the-physical-controls-and-saved-words
                        (:instance stories260k-fit03-the-actual-tape-and-cache-length-contacts-read-the-related-reference-counts
                                   (reference sampled))
                        (:instance s03-a-legal-inference-length-fits-the-physical-counter
                                   (tape (acl2::tp-get :tape sampled)))
                        (:instance s03-the-terminal-source-service-record-has-the-ordered-effects-of-the-reference-cycle
                                   (lo (car ,rng)) (hi (cadr ,rng)) (seed-lo (car ,seed)) (seed-hi (cadr ,seed))
                                   (upper ,upper) (lower ,lower)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-trained-work-edge s260-pin (:e svar))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
