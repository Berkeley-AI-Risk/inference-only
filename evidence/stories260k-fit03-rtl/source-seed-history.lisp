(in-package "SV")
(include-book "source-seed-lifecycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-saved-seed-and-generator (prior)
  (svexlist-eval (s03-work-low-equations *s03-sampler-seed-paths*) prior))

(defconst *s03-seed-command-contact-paths* (take 6 *s03-seed-contact-input-paths*))

(defund s03-seed-command-at-clock (pre)
  (s03-measured-paths *s03-seed-command-contact-paths* pre))

(defund s03-seed-command-model-step (words command)
  (s03-reference-seed-clock (car command) (cadr command) (caddr command)
    (cadddr command) (car (cddddr command)) (cadr (cddddr command)) (take 2 words) (nthcdr 2 words)))

(defund s03-measured-seed-command-defined-p (command)
  (b* (((list rst clear settings seed phase row) command))
    (and (bitp rst) (bitp clear) (bitp settings) (unsigned-byte-p 4 phase)
         (unsigned-byte-p 9 (4vec->upper row)) (unsigned-byte-p 9 (4vec->lower row))
         (or (not (equal phase 9)) (integerp row))
         (unsigned-byte-p 128 (4vec->upper seed)) (unsigned-byte-p 128 (4vec->lower seed))
         (or (equal rst 0) (equal clear 1) (equal settings 0) (integerp seed)))))

(defund s03-seed-word-tuple-defined-p (words)
  (and (true-listp words) (equal (len words) 4)
       (unsigned-byte-p 64 (car words)) (unsigned-byte-p 64 (cadr words))
       (unsigned-byte-p 64 (caddr words)) (unsigned-byte-p 64 (cadddr words))))

(local (defthmd s03-seed-output-paths-carry-saved-registers
  (s03-contact-saved-state-check-p *s03-sampler-seed-paths*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-contact-saved-state-check-p)) (theory 'minimal-theory))))))

(local (defthmd s03-seed-lifecycle-inputs-are-the-measured-command-and-old-words
  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
         (append (s03-seed-command-at-clock pre) (s03-measured-paths *s03-sampler-seed-paths* pre)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-seed-command-at-clock)))))

(local (defthmd s03-a-measured-four-state-connection-reads-back-both-rails
  (equal (4vec (4vec->upper (svex-env-lookup key pre)) (4vec->lower (svex-env-lookup key pre)))
         (svex-env-lookup key pre))
  :hints (("Goal" :use ((:instance 4vec-elim (x (svex-env-lookup key pre))))))))

(local (defthmd s03-a-defined-contact-has-equal-rails
  (implies (integerp value)
    (equal (4vec->upper value) (4vec->lower value)))
  :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower 4vec-fix 4vec-p)))))

(local (defthmd s03-source-seed-measurements-are-the-four-saved-words-around-the-clock
  (b* (((mv next pre post) (s03-source-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-measured-paths *s03-sampler-seed-paths* pre) (s03-saved-seed-and-generator prior))
         (equal (s03-measured-paths *s03-sampler-seed-paths* post) (s03-saved-seed-and-generator next))))
  :hints (("Goal"
           :use (s03-seed-output-paths-carry-saved-registers
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sampler-seed-paths*))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-sampler-seed-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-saved-seed-and-generator (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-seed-command-order-exposes-the-pending-seed-and-sampler-row
  (let ((command (s03-seed-command-at-clock pre)))
    (and (equal (cadddr command) (svex-env-lookup "pending_seed" pre))
         (equal (cadr (cddddr command)) (svex-env-lookup (make-svar :name '("sampler" . "row")) pre))))
  :hints (("Goal" :in-theory (enable s03-seed-command-at-clock s03-measured-paths)))))

(local (defthmd s03-the-read-seed-command-is-the-complete-six-item-list
  (let ((command (s03-seed-command-at-clock pre)))
    (equal command (list (car command) (cadr command) (caddr command) (cadddr command)
                         (car (cddddr command)) (cadr (cddddr command)))))
  :hints (("Goal" :in-theory (enable s03-seed-command-at-clock s03-measured-paths)))))

(local (defthm s03-defined-seed-words-are-their-complete-four-item-list
  (implies (s03-seed-word-tuple-defined-p words)
    (equal words (list (car words) (cadr words) (caddr words) (cadddr words))))
  :hints (("Goal" :in-theory (enable s03-seed-word-tuple-defined-p len true-listp)))
  :rule-classes nil))

(local (defthmd s03-generator-lifecycle-on-a-measured-command-and-known-old-words
  (b* (((mv & pre post) (s03-source-edge env))
       (command (s03-seed-command-at-clock pre)))
    (implies (and (equal (s03-measured-paths *s03-sampler-seed-paths* pre) old)
                  (s03-seed-word-tuple-defined-p old) (s03-measured-seed-command-defined-p command))
      (equal (s03-measured-paths *s03-sampler-seed-paths* post)
             (s03-seed-command-model-step old command))))
  :hints (("Goal"
           :use ((:instance s03-seed-lifecycle-inputs-are-the-measured-command-and-old-words
                            (pre (mv-nth 1 (s03-source-edge env))))
                 (:instance s03-the-read-seed-command-is-the-complete-six-item-list
                            (pre (mv-nth 1 (s03-source-edge env))))
                 (:instance s03-defined-seed-words-are-their-complete-four-item-list (words old))
                 (:instance s03-seed-command-order-exposes-the-pending-seed-and-sampler-row
                            (pre (mv-nth 1 (s03-source-edge env))))
                 (:instance s03-a-measured-four-state-connection-reads-back-both-rails
                            (pre (mv-nth 1 (s03-source-edge env))) (key "pending_seed"))
                 (:instance s03-a-measured-four-state-connection-reads-back-both-rails
                            (pre (mv-nth 1 (s03-source-edge env))) (key (make-svar :name '("sampler" . "row"))))
                 (:instance stories260k-fit03-physical-generator-resets-rewinds-seeds-advances-and-holds
                            (rst (car (s03-seed-command-at-clock (mv-nth 1 (s03-source-edge env)))))
                            (clear (cadr (s03-seed-command-at-clock (mv-nth 1 (s03-source-edge env)))))
                            (settings (caddr (s03-seed-command-at-clock (mv-nth 1 (s03-source-edge env)))))
                            (phase (car (cddddr (s03-seed-command-at-clock (mv-nth 1 (s03-source-edge env))))))
                            (row-upper (4vec->upper (svex-env-lookup (make-svar :name '("sampler" . "row")) (mv-nth 1 (s03-source-edge env)))))
                            (row-lower (4vec->lower (svex-env-lookup (make-svar :name '("sampler" . "row")) (mv-nth 1 (s03-source-edge env)))))
                            (seed-upper (4vec->upper (svex-env-lookup "pending_seed" (mv-nth 1 (s03-source-edge env)))))
                            (seed-lower (4vec->lower (svex-env-lookup "pending_seed" (mv-nth 1 (s03-source-edge env)))))
                            (seed-lo (car old))
                            (seed-hi (cadr old))
                            (state-lo (caddr old))
                            (state-hi (cadddr old))))
           :in-theory (union-theories '(s03-seed-word-tuple-defined-p s03-seed-command-model-step
                                       s03-measured-seed-command-defined-p
                                       s03-a-defined-contact-has-equal-rails car-cons cdr-cons
                                       binary-append (:e take) take (:e nthcdr) nthcdr
                                       (:e not) (:e equal) (:e zp) (:e binary-+) (:e consp))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-defined-generator-commands-advance-the-actual-saved-words-by-the-reference-rule
  (b* (((mv next pre &) (s03-source-edge (s03-source-edge-environment prior pins common)))
       (old (s03-saved-seed-and-generator prior))
       (command (s03-seed-command-at-clock pre)))
    (implies (and (s03-seed-word-tuple-defined-p old) (s03-measured-seed-command-defined-p command))
      (equal (s03-saved-seed-and-generator next)
             (s03-seed-command-model-step old command))))
  :hints (("Goal"
           :use (s03-source-seed-measurements-are-the-four-saved-words-around-the-clock
                 (:instance s03-generator-lifecycle-on-a-measured-command-and-known-old-words
                            (env (s03-source-edge-environment prior pins common)) (old (s03-saved-seed-and-generator prior))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(local (defthmd s03-generator-reference-operations-produce-two-defined-64-bit-words
  (and (let ((words (acl2::ts-initial seed)))
         (and (true-listp words) (equal (len words) 2)
              (unsigned-byte-p 64 (car words)) (unsigned-byte-p 64 (cadr words))))
       (let ((words (acl2::ts-advance old)))
         (and (true-listp words) (equal (len words) 2)
              (unsigned-byte-p 64 (car words)) (unsigned-byte-p 64 (cadr words)))))
  :hints (("Goal"
           :in-theory (enable acl2::ts-initial acl2::ts-advance acl2::ts-u64 acl2::ts-rotl)))))

(local (defthmd s03-defined-generator-words-are-closed-under-the-reference-seed-command
  (implies (s03-seed-word-tuple-defined-p old)
    (s03-seed-word-tuple-defined-p (s03-seed-command-model-step old command)))
  :hints (("Goal"
           :use (s03-generator-reference-operations-produce-two-defined-64-bit-words
                 (:instance s03-generator-reference-operations-produce-two-defined-64-bit-words
                            (seed (cadddr command)) (old (nthcdr 2 old))))
           :in-theory (e/d (s03-seed-command-model-step s03-reference-seed-clock s03-seed-word-tuple-defined-p)
                           (acl2::ts-initial acl2::ts-advance))))))

(defun s03-seed-command-history-p (commands)
  (if (endp commands) t
    (and (s03-measured-seed-command-defined-p (car commands)) (s03-seed-command-history-p (cdr commands)))))

(defun s03-run-reference-seed-command-history (commands old)
  (if (endp commands) old
    (s03-run-reference-seed-command-history (cdr commands) (s03-seed-command-model-step old (car commands)))))

(defun s03-observe-seed-command-history (pins prior common)
  (if (endp pins) (mv prior nil)
    (b* (((mv next pre &) (s03-configured-source-edge prior (car pins) common))
         ((mv final tail) (s03-observe-seed-command-history (cdr pins) next common)))
      (mv final (cons (s03-seed-command-at-clock pre) tail)))))

(defthm stories260k-fit03-the-actual-saved-seed-and-generator-follow-the-entire-defined-command-history
  (b* (((mv final commands) (s03-observe-seed-command-history pins prior common))
       (old (s03-saved-seed-and-generator prior)))
    (implies (and (s03-seed-word-tuple-defined-p old) (s03-seed-command-history-p commands))
      (and (equal (s03-saved-seed-and-generator final) (s03-run-reference-seed-command-history commands old))
           (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator final)))))
  :hints (("Goal" :induct (s03-observe-seed-command-history pins prior common)
           :in-theory (disable s03-source-edge s03-source-edge-environment s03-seed-word-tuple-defined-p
                               s03-seed-command-model-step s03-seed-command-at-clock s03-saved-seed-and-generator))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-defined-generator-commands-advance-the-actual-saved-words-by-the-reference-rule
                            (pins (car pins)))
                 (:instance s03-defined-generator-words-are-closed-under-the-reference-seed-command
                            (old (s03-saved-seed-and-generator prior))
                            (command (s03-seed-command-at-clock (mv-nth 1 (s03-configured-source-edge prior (car pins) common))))))))
  :rule-classes nil)
