(in-package "SV")
(include-book "source-seed-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defconst *s03-idle-generator-bindings* (list (cons "rst_n" 1) (cons "clear" 0) (cons "seed_write" 0)
        (cons (make-svar :name "phase" :delay 1) 0))))

(local (defconst *s03-generator-idle-result-expressions*
  (list (svex-call 'concat (list 64 (make-svar :name "seed_lo" :delay 1) 0))
        (svex-call 'concat (list 64 (make-svar :name "seed_hi" :delay 1) 0))
        (svex-call 'concat (list 64 (make-svar :name "state_lo" :delay 1) 0))
        (svex-call 'concat (list 64 (make-svar :name "state_hi" :delay 1) 0)))))

(local (defthmd s03-idle-controls-specialize-the-compiled-generator-to-its-four-old-words
  (s03-four-state-list-equal-p
   (s260-specialize-expressions *s03-seed-equations* *s03-idle-generator-bindings*)
   *s03-generator-idle-result-expressions*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-idle-generator-inputs-bind-the-released-hold-controls
  (s260-binding-agrees-p *s03-idle-generator-bindings*
    (pairlis$ *s03-seed-contact-input-keys*
      (list 1 0 0 payload 0 row seed-lo seed-hi lo hi)))
  :hints (("Goal"
           :in-theory (e/d (s260-binding-agrees-p acl2::pairlis$ svex-env-lookup-of-cons-split)
                           (svex-env-lookup))))))

(local (defthmd s03-unsigned-generator-hold-words-are-unchanged-by-their-compiled-mask
  (implies (unsigned-byte-p 64 word)
    (equal (4vec-concat 64 word 0) word))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->lower 4vec->upper acl2::loghead-identity)))))

(local (defthmd s03-the-specialized-idle-expressions-evaluate-to-all-four-old-generator-words
  (implies (and (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
    (equal (svexlist-eval *s03-generator-idle-result-expressions*
             (pairlis$ *s03-seed-contact-input-keys*
               (list 1 0 0 payload 0 row seed-lo seed-hi lo hi)))
           (list seed-lo seed-hi lo hi)))
  :hints (("Goal"
           :in-theory (e/d (acl2::pairlis$ svexlist-eval svex-eval svex-kind svex-var->name
                            svex-env-fastlookup svex-env-lookup-of-cons-split svex-apply
                            s03-unsigned-generator-hold-words-are-unchanged-by-their-compiled-mask)
                           (svex-env-lookup 4vec-concat))
           :do-not-induct t))))

(local (defthmd s03-a-released-idle-generator-clock-holds-all-four-words-for-any-unused-payload-and-row
  (implies (and (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
    (equal (s03-seed-clock-contact-values (list 1 0 0 payload 0 row seed-lo seed-hi lo hi))
           (list seed-lo seed-hi lo hi)))
  :hints (("Goal"
           :use (s03-idle-controls-specialize-the-compiled-generator-to-its-four-old-words
                 s03-the-idle-generator-inputs-bind-the-released-hold-controls
                 s03-the-specialized-idle-expressions-evaluate-to-all-four-old-generator-words
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-seed-equations*) (bindings *s03-idle-generator-bindings*)
                            (env (pairlis$ *s03-seed-contact-input-keys*
                                   (list 1 0 0 payload 0 row seed-lo seed-hi lo hi))))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-seed-equations* *s03-idle-generator-bindings*))
                            (ys *s03-generator-idle-result-expressions*)
                            (env (pairlis$ *s03-seed-contact-input-keys*
                                   (list 1 0 0 payload 0 row seed-lo seed-hi lo hi)))))
           :in-theory (union-theories '(s03-seed-clock-contact-values) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-idle-generator-contacts-project-the-four-saved-clock-words
  (s03-contact-saved-state-check-p *s03-sampler-seed-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-released-idle-source-clock-preserves-the-saved-seed-and-generator
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                         (list 1 0 0 payload 0 row seed-lo seed-hi lo hi)))
      (equal (s03-saved-seed-and-generator next) (list seed-lo seed-hi lo hi))))
  :hints (("Goal"
           :use (s03-a-released-idle-generator-clock-holds-all-four-words-for-any-unused-payload-and-row
                 s03-idle-generator-contacts-project-the-four-saved-clock-words
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sampler-seed-paths*))
                 (:instance stories260k-fit03-post-edge-seed-and-rng-words-use-the-measured-inputs
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-seed-contact-input-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-sampler-seed-paths*) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-saved-seed-and-generator (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
