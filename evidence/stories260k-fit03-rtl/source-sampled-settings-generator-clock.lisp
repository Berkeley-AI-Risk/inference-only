(in-package "SV")
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-unsigned"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-six-settings-generator-contacts-read-the-command-and-sampler-phase
  (equal (s03-seed-command-at-clock pre)
         (list (s260-pin "rst_n" pre) (s260-pin "clear" pre)
               (s260-pin "seed_write" pre) (s260-pin "pending_seed" pre)
               (s260-pin '("sampler" . "phase") pre) (s260-pin '("sampler" . "row") pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-seed-command-at-clock s03-measured-paths s260-pin
                                        car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-accepted-settings-write-defines-the-seed-command-and-initializes-both-pairs
  (implies (and (unsigned-byte-p 128 seed)
                (unsigned-byte-p 9 (4vec->upper row)) (unsigned-byte-p 9 (4vec->lower row)))
    (and (s03-measured-seed-command-defined-p (list 1 0 1 seed 0 row))
         (equal (s03-seed-command-model-step old (list 1 0 1 seed 0 row))
                (append (acl2::ts-initial seed) (acl2::ts-initial seed)))))
  :hints (("Goal"
           :in-theory (enable s03-measured-seed-command-defined-p s03-seed-command-model-step
                              s03-reference-seed-clock 4vec->upper 4vec->lower)))))

(local (defthmd s03-the-settings-generator-output-contacts-are-checked-saved-register-projections
  (s03-contact-saved-state-check-p *s03-sampler-seed-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-post-settings-generator-observer-decodes-the-binary-saved-words
  (implies (and (equal (s03-measured-paths *s03-sampler-seed-paths* post)
                       (list config-lo config-hi live-lo live-hi))
                (unsigned-byte-p 64 live-lo) (unsigned-byte-p 64 live-hi))
    (equal (s03-sampler-effect-rng post) (list live-lo live-hi)))
  :hints (("Goal"
           :use ((:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 64) (raw live-lo))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 64) (raw live-hi)))
           :in-theory (e/d (s03-measured-paths s03-sampler-effect-rng s03-sampler-effect-word
                            s260-pin cons-equal car-cons cdr-cons)
                           (svex-env-lookup s260-pin-word))
           :do-not-induct t))))

(defthmd s03-the-physical-settings-write-installs-the-new-seed-and-reports-the-initial-generator
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       (seed (s260-pin "pending_seed" pre))
       (row (s260-pin '("sampler" . "row") pre))
       (initial (acl2::ts-initial seed)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "seed_write" pre) 1) (equal (s260-pin '("sampler" . "phase") pre) 0)
                  (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
                  (unsigned-byte-p 128 seed)
                  (unsigned-byte-p 9 (4vec->upper row)) (unsigned-byte-p 9 (4vec->lower row)))
      (and (equal (s03-saved-seed-and-generator next) (append initial initial))
           (equal (s03-observed-sampler-command-effects pre post edge)
                  (list (list :set-seed edge seed initial))))))
  :hints (("Goal"
           :use (stories260k-fit03-defined-generator-commands-advance-the-actual-saved-words-by-the-reference-rule
                 s03-the-settings-generator-output-contacts-are-checked-saved-register-projections
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sampler-seed-paths*))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-seed-command-contact-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-six-settings-generator-contacts-read-the-command-and-sampler-phase
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-an-accepted-settings-write-defines-the-seed-command-and-initializes-both-pairs
                            (old (s03-saved-seed-and-generator prior))
                            (seed (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge
                                                            (s03-source-edge-environment prior pins common)))))
                            (row (s260-pin '("sampler" . "row") (mv-nth 1 (s03-work-edge
                                                          (s03-source-edge-environment prior pins common))))))
                 (:instance s03-reference-initial-generator-is-a-pair-of-unsigned-64-bit-words
                            (seed (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge
                                                            (s03-source-edge-environment prior pins common))))))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 128) (raw (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge
                                                            (s03-source-edge-environment prior pins common))))))
                 (:instance s03-the-post-settings-generator-observer-decodes-the-binary-saved-words
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (config-lo (car (acl2::ts-initial (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge
                                                              (s03-source-edge-environment prior pins common)))))))
                            (config-hi (cadr (acl2::ts-initial (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge
                                                              (s03-source-edge-environment prior pins common)))))))
                            (live-lo (car (acl2::ts-initial (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge
                                                              (s03-source-edge-environment prior pins common)))))))
                            (live-hi (cadr (acl2::ts-initial (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge
                                                              (s03-source-edge-environment prior pins common)))))))))
           :in-theory (union-theories '(s03-saved-seed-and-generator s03-seed-command-at-clock
                                        s03-observed-sampler-command-effects binary-append car-cons cdr-cons
                                        (:e posp) (:e endp) (:e equal) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
