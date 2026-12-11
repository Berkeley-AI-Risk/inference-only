(in-package "SV")
(include-book "source-sampled-reset-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-evaluating-a-measured-variable-looks-up-its-value
  (implies (svex-case term :var)
    (equal (svex-eval term env) (svex-env-lookup (svex-var->name term) env)))
  :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd s03-the-compiled-low-reset-probe-reads-the-supplied-service-reset
  (equal (svexlist-eval (s03-work-low-equations '("rst_n"))
                       (s03-source-edge-environment prior pins common))
         (list (4vec-concat 1 (car pins) 0)))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval-of-cons svexlist-eval-nil
                            s03-evaluating-a-measured-variable-looks-up-its-value
                            svex-apply svex-env-lookup-of-cons-split s03-source-edge-environment
                            (:e s03-work-low-equations) (:e svex-kind) (:e svex-var->name) (:e equal))
                           (s03-work-low-equations svex-eval svex-env-lookup
                            s03-source-config svex-env-extract))))))

(defthmd s03-the-work-clock-measures-the-binary-reset-input
  (implies (bitp (car pins))
    (equal (s260-pin "rst_n" (mv-nth 1 (s03-work-edge
                            (s03-source-edge-environment prior pins common))))
           (car pins)))
  :hints (("Goal"
           :use (s03-the-compiled-low-reset-probe-reads-the-supplied-service-reset
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths '("rst_n")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal bitp
                                        (:e s03-known-measured-paths-p) (:e endp)
                                        (:e 4vec-concat) (:e equal))
                                      (theory 'minimal-theory))
           :cases ((equal (car pins) 0))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-four-seed-contacts-are-checked-saved-register-projections
  (s03-contact-saved-state-check-p *s03-sampler-seed-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-generator-inputs-contain-the-command-prefix-and-saved-words
  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
         (cons (s260-pin "rst_n" pre)
          (cons (s260-pin "clear" pre)
           (cons (s260-pin "seed_write" pre)
            (cons (s260-pin "pending_seed" pre)
             (append (s03-measured-paths '(("sampler" . "phase") ("sampler" . "row")) pre)
                     (s03-measured-paths *s03-sampler-seed-paths* pre)))))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin binary-append)
                           (svex-env-lookup))))))

(defthmd s03-reference-initial-generator-is-a-pair-of-unsigned-64-bit-words
  (let ((pair (acl2::ts-initial seed)))
    (and (equal pair (list (car pair) (cadr pair)))
         (unsigned-byte-p 64 (car pair))
         (unsigned-byte-p 64 (cadr pair))))
  :hints (("Goal" :in-theory (enable acl2::ts-initial acl2::ts-u64))))

(defthmd s03-the-work-clock-measures-the-reference-seed-and-generator-from-the-related-saved-state
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (phase-and-row (s03-measured-paths '(("sampler" . "phase") ("sampler" . "row")) pre)))
    (implies (and (bitp (car pins))
                  (s03-service-command-state-matches-reference-p prior reference))
      (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
             (list* (car pins) (s260-pin "clear" pre) (s260-pin "seed_write" pre)
                    (s260-pin "pending_seed" pre) (car phase-and-row) (cadr phase-and-row)
                    (append (acl2::ts-initial (acl2::tp-get :seed reference))
                            (acl2::tp-get :rng reference))))))
  :hints (("Goal"
           :use (s03-the-four-seed-contacts-are-checked-saved-register-projections
                 s03-the-work-clock-measures-the-binary-reset-input
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sampler-seed-paths*))
                 (:instance s03-the-measured-generator-inputs-contain-the-command-prefix-and-saved-words
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-service-command-state-matches-reference-p
                                        s03-saved-seed-and-generator s03-measured-paths
                                        car-cons cdr-cons binary-append (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
