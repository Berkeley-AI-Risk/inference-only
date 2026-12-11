(in-package "SV")
(include-book "source-sampled-settings-idle-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-settings-phase-path* '(("sampler" . "phase"))))
(local (defconst *s03-settings-phase-input* (car (s03-work-low-equations '("seed_write")))))
(local (defconst *s03-settings-phase-successor* (s03-work-high-equations *s03-settings-phase-path*)))
(local (defconst *s03-settings-phase-conflict*
  (s03-command-with-nonzero-observation *s03-settings-phase-input* *s03-settings-phase-successor*)))

(local (make-event
  (s260-lrat-equality-event '*s03-settings-phase-proof* *s03-settings-phase-conflict* 0)))

(local (defthmd s03-the-settings-strobe-and-live-successor-phase-have-a-checked-disjointness-certificate
  (and (s03-known-measured-paths-p '("seed_write") *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-settings-phase-path* *s03-work-probe-equations*)
       (equal (len *s03-settings-phase-successor*) 1)
       (s260-checked-equality-p *s03-settings-phase-conflict* 0 *s03-settings-phase-proof*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e len) (:e equal)
                                        (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-settings-cannot-leave-the-physical-sampler-busy
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (equal (s260-pin "seed_write" pre) 1)
      (equal (s03-measured-paths *s03-settings-phase-path* post) '(0))))
  :hints (("Goal"
           :use (s03-the-settings-strobe-and-live-successor-phase-have-a-checked-disjointness-certificate
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("seed_write")))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes (paths *s03-settings-phase-path*))
                 (:instance s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
                            (command *s03-settings-phase-input*) (checks *s03-settings-phase-successor*)
                            (proof *s03-settings-phase-proof*)))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        svexlist-eval-of-cons svexlist-eval-nil (:e s03-work-low-equations)
                                        (:e s03-work-high-equations)
                                        (:e s03-command-with-nonzero-observation) (:e len) (:e repeat)
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-first-saved-sampler-expression-is-the-physical-phase-word
  (equal (svexlist-eval (s03-work-low-equations *s03-settings-phase-path*) prior)
         (list (car (s03-service-sampler-state prior))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-service-sampler-state svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-work-low-equations) (:e car) car-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-physical-settings-write-leaves-the-typed-actual-sampler-idle
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (equal (s260-pin "seed_write" pre) 1)
      (and (s03-typed-sampler-registers-p (s03-service-sampler-state next))
           (equal (car (s03-service-sampler-state next)) 0))))
  :hints (("Goal"
           :use ((:instance s03-settings-cannot-leave-the-physical-sampler-busy
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-settings-phase-path*))
                 (:instance s03-the-first-saved-sampler-expression-is-the-physical-phase-word
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (env (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(cons-equal car-cons cdr-cons (:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
