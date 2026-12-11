(in-package "SV")
(include-book "source-seed-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-unsigned"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defconst *s03-clear-generator-bindings* '(("rst_n" . 1) ("clear" . 1))))

(local (defconst *s03-generator-clear-result-expressions*
  (let ((lo (svex-call 'concat (list 64 (make-svar :name "seed_lo" :delay 1) 0)))
        (hi (svex-call 'concat (list 64 (make-svar :name "seed_hi" :delay 1) 0))))
    (list lo hi lo hi))))

(local (defthmd s03-clear-specializes-the-compiled-generator-equations-to-the-configured-seed-words
  (s03-four-state-list-equal-p
   (s260-specialize-expressions *s03-seed-equations* *s03-clear-generator-bindings*)
   *s03-generator-clear-result-expressions*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-clearing-seed-inputs-bind-the-released-clear-command
  (s260-binding-agrees-p *s03-clear-generator-bindings*
    (pairlis$ *s03-seed-contact-input-keys*
      (list 1 1 settings payload phase row seed-lo seed-hi lo hi)))
  :hints (("Goal"
           :in-theory (e/d (s260-binding-agrees-p acl2::pairlis$ svex-env-lookup-of-cons-split)
                           (svex-env-lookup))))))

(local (defthmd s03-unsigned-seed-words-are-unchanged-by-their-compiled-mask
  (implies (unsigned-byte-p 64 word)
    (equal (4vec-concat 64 word 0) word))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->lower 4vec->upper acl2::loghead-identity)))))

(local (defthmd s03-the-specialized-generator-clear-expressions-evaluate-to-two-copies-of-the-seed
  (implies (and (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi))
    (equal (svexlist-eval *s03-generator-clear-result-expressions*
             (pairlis$ *s03-seed-contact-input-keys*
               (list 1 1 settings payload phase row seed-lo seed-hi lo hi)))
           (list seed-lo seed-hi seed-lo seed-hi)))
  :hints (("Goal"
           :in-theory (e/d (acl2::pairlis$ svexlist-eval svex-eval svex-kind svex-var->name
                            svex-env-fastlookup svex-env-lookup-of-cons-split svex-apply
                            s03-unsigned-seed-words-are-unchanged-by-their-compiled-mask)
                           (svex-env-lookup 4vec-concat))
           :do-not-induct t))))

(local (defthmd s03-a-released-clear-rewinds-the-generator-regardless-of-unused-command-words
  (implies (and (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi))
    (equal (s03-seed-clock-contact-values (list 1 1 settings payload phase row seed-lo seed-hi lo hi))
           (list seed-lo seed-hi seed-lo seed-hi)))
  :hints (("Goal"
           :use (s03-clear-specializes-the-compiled-generator-equations-to-the-configured-seed-words
                 s03-the-measured-clearing-seed-inputs-bind-the-released-clear-command
                 s03-the-specialized-generator-clear-expressions-evaluate-to-two-copies-of-the-seed
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-seed-equations*) (bindings *s03-clear-generator-bindings*)
                            (env (pairlis$ *s03-seed-contact-input-keys*
                                   (list 1 1 settings payload phase row seed-lo seed-hi lo hi))))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-seed-equations* *s03-clear-generator-bindings*))
                            (ys *s03-generator-clear-result-expressions*)
                            (env (pairlis$ *s03-seed-contact-input-keys*
                                   (list 1 1 settings payload phase row seed-lo seed-hi lo hi)))))
           :in-theory (union-theories '(s03-seed-clock-contact-values) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-four-cleared-generator-probes-decode-the-rewound-live-pair
  (implies (and (equal (s03-measured-paths *s03-sampler-seed-paths* post)
                       (list seed-lo seed-hi seed-lo seed-hi))
                (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi))
    (equal (s03-sampler-effect-rng post) (list seed-lo seed-hi)))
  :hints (("Goal"
           :use ((:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (raw seed-lo) (width 64))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (raw seed-hi) (width 64)))
           :in-theory (e/d (s03-measured-paths s03-sampler-effect-rng s03-sampler-effect-word
                            s260-pin cons-equal car-cons cdr-cons)
                           (svex-env-lookup s260-pin-word))
           :do-not-induct t))))

(local (defthmd s03-cleared-generator-contacts-are-the-saved-words
  (s03-contact-saved-state-check-p *s03-sampler-seed-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p)) (theory 'minimal-theory))))))

(defthmd s03-the-released-source-clear-restores-the-configured-generator-in-the-record-and-saved-state
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                         (list 1 1 settings payload phase row seed-lo seed-hi lo hi)))
      (and (equal (s03-saved-seed-and-generator next) (list seed-lo seed-hi seed-lo seed-hi))
           (equal (s03-sampler-effect-rng post) (list seed-lo seed-hi)))))
  :hints (("Goal"
           :use (s03-cleared-generator-contacts-are-the-saved-words
                 s03-a-released-clear-rewinds-the-generator-regardless-of-unused-command-words
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sampler-seed-paths*))
                 (:instance stories260k-fit03-post-edge-seed-and-rng-words-use-the-measured-inputs
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-seed-contact-input-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-sampler-seed-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-four-cleared-generator-probes-decode-the-rewound-live-pair
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-saved-seed-and-generator (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
