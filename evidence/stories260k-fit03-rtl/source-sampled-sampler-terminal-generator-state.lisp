(in-package "SV")
(include-book "source-sampled-sampler-terminal-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-seed-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-terminal-seed-command-advances-the-saved-running-pair-and-holds-the-configured-pair
  (equal (s03-seed-command-model-step (cons lo (cons hi running)) (list 1 0 0 pending 9 511))
         (list* lo hi (acl2::ts-advance running)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-seed-command-model-step s03-reference-seed-clock
                                        take nthcdr binary-append car-cons cdr-cons
                                        (:e binary-+) (:e zp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-defined-reference-advance-returns-two-unsigned-64-bit-words
  (let ((result (acl2::ts-advance old)))
    (and (equal result (list (car result) (cadr result)))
         (unsigned-byte-p 64 (car result))
         (unsigned-byte-p 64 (cadr result))))
  :hints (("Goal" :in-theory (enable acl2::ts-advance acl2::ts-u64 acl2::ts-rotl)))))

(local (defthmd s03-two-defined-seed-pairs-make-a-defined-saved-tuple
  (implies (and (equal seed (list (car seed) (cadr seed)))
                (equal running (list (car running) (cadr running)))
                (unsigned-byte-p 64 (car seed)) (unsigned-byte-p 64 (cadr seed))
                (unsigned-byte-p 64 (car running)) (unsigned-byte-p 64 (cadr running)))
    (s03-seed-word-tuple-defined-p (append seed running)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-seed-word-tuple-defined-p true-listp len binary-append
                                        car-cons cdr-cons (:e endp) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,work))
       (next `(mv-nth 0 ,work))
       (source `(s03-source-edge ,env))
       (command `(s03-seed-command-at-clock (mv-nth 1 ,source)))
       (pending `(s260-pin "pending_seed" ,pre))
       (data `(list 1 0 0 ,pending 9 511))
       (seed '(acl2::ts-initial (acl2::tp-get :seed sampled)))
       (rng '(acl2::tp-get :rng sampled))
       (saved '(s03-service-sampler-state prior))
       (base `((equal (car pins) 1)
               (s03-active-sampler-command-history-state-p prior edge sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget ,saved) 1)
               (s03-physical-core-engines-are-parked-p prior)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (s03-sampler-numeric-registers-match-p ,saved sampled))))
    `(progn
       (local (defthmd s03-the-related-terminal-clock-presents-a-defined-generator-command
         (implies (and ,@base)
           (and (equal ,command ,data)
                (s03-measured-seed-command-defined-p ,data)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths *s03-seed-command-contact-paths*) (env ,env))
                        (:instance s03-the-measured-parser-winner-and-pending-seed-ports-have-their-declared-four-state-widths
                                   (env ,env)))
                  :in-theory (union-theories '(s03-seed-command-at-clock s03-measured-seed-command-defined-p
                                               s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                               (:e s03-known-measured-paths-p) (:e svar) (:e endp) (:e bitp)
                                               (:e 4vec->upper) (:e 4vec->lower) (:e unsigned-byte-p)
                                               (:e integerp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-terminal-sampler-clock-saves-the-exact-advanced-generator-and-retains-its-configured-seed
         (implies (and ,@base)
           (and (equal (s03-saved-seed-and-generator ,next)
                       (append ,seed (acl2::ts-advance ,rng)))
                (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,next))))
         :hints (("Goal"
                  :use (s03-the-related-terminal-clock-presents-a-defined-generator-command
                        (:instance stories260k-fit03-defined-generator-commands-advance-the-actual-saved-words-by-the-reference-rule
                                   (common ,common))
                        (:instance s03-work-projection-preserves-the-source-state (env ,env))
                        (:instance s03-reference-initial-generator-is-a-pair-of-unsigned-64-bit-words
                                   (seed (acl2::tp-get :seed sampled)))
                        (:instance s03-the-defined-reference-advance-returns-two-unsigned-64-bit-words (old ,rng))
                        (:instance s03-two-defined-seed-pairs-make-a-defined-saved-tuple
                                   (seed ,seed) (running (acl2::ts-advance ,rng)))
                        (:instance s03-a-terminal-seed-command-advances-the-saved-running-pair-and-holds-the-configured-pair
                                   (lo (car ,seed)) (hi (cadr ,seed)) (running ,rng) (pending ,pending)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p
                                               s03-service-command-state-matches-reference-p
                                               binary-append car-cons cdr-cons
                                               (:e endp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
