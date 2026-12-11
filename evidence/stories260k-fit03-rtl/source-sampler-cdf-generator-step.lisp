(in-package "SV")
(include-book "source-seed-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-unsigned"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-reference-generator-advance-produces-two-defined-words
  (b* ((next (acl2::ts-advance rng)))
    (and (equal next (list (car next) (cadr next)))
         (unsigned-byte-p 64 (car next)) (unsigned-byte-p 64 (cadr next))))
  :hints (("Goal" :in-theory (enable acl2::ts-advance acl2::ts-u64 acl2::ts-rotl)))))

(local (defthmd s03-measured-generator-tuple-gives-the-observer-its-two-running-words
  (implies (and (equal (s03-measured-paths *s03-sampler-seed-paths* observation)
                       (list seed-lo seed-hi lo hi))
                (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
    (equal (s03-sampler-effect-rng observation) (list lo hi)))
  :hints (("Goal"
           :use ((:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 64) (raw lo))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 64) (raw hi)))
           :in-theory (e/d (s03-measured-paths s03-sampler-effect-rng s03-sampler-effect-word
                            s260-pin cons-equal)
                           (s260-pin-word svex-env-lookup unsigned-byte-p))
           :do-not-induct t))))

(local (defthmd s03-seed-contact-vector-exposes-its-saved-seed-and-running-words
  (implies (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                  (list 1 0 0 seed 9 511 seed-lo seed-hi lo hi))
    (equal (s03-measured-paths *s03-sampler-seed-paths* pre)
           (list seed-lo seed-hi lo hi)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths cons-equal) (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-source-and-work-observations-agree-on-the-generator-clock
  (and (equal (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-work-edge env)))
              (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-source-edge env))))
       (equal (s03-measured-paths *s03-sampler-seed-paths* (mv-nth 2 (s03-work-edge env)))
              (s03-measured-paths *s03-sampler-seed-paths* (mv-nth 2 (s03-source-edge env)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-seed-contact-input-paths*))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-sampler-seed-paths*)))
           :in-theory (union-theories '((:e s03-known-measured-paths-p)) (theory 'minimal-theory))))))

(defthmd s03-terminal-cdf-observer-reports-the-saved-generator-and-its-exact-advance
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower)
                  (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                         (list 1 0 0 (4vec upper lower) 9 511 seed-lo seed-hi lo hi)))
      (and (equal (s03-sampler-effect-rng pre) (list lo hi))
           (equal (s03-sampler-effect-rng post) (acl2::ts-advance (list lo hi))))))
  :hints (("Goal"
           :use (s03-source-and-work-observations-agree-on-the-generator-clock
                 (:instance stories260k-fit03-source-terminal-sample-advances-the-actual-rng-words
                            (state-lo lo) (state-hi hi))
                 (:instance s03-reference-generator-advance-produces-two-defined-words
                            (rng (list lo hi)))
                 (:instance s03-seed-contact-vector-exposes-its-saved-seed-and-running-words
                            (pre (mv-nth 1 (s03-work-edge env))) (seed (4vec upper lower)))
                 (:instance s03-measured-generator-tuple-gives-the-observer-its-two-running-words
                            (observation (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-measured-generator-tuple-gives-the-observer-its-two-running-words
                            (observation (mv-nth 2 (s03-work-edge env)))
                            (lo (car (acl2::ts-advance (list lo hi))))
                            (hi (cadr (acl2::ts-advance (list lo hi))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
