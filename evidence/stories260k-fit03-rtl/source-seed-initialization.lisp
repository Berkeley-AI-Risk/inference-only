(in-package "SV")
(include-book "source-seed-contact-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-seed-reset-controls* '(("rst_n" . 0)))
(defconst *s03-seed-settings-controls* '(("rst_n" . 1) ("clear" . 0) ("seed_write" . 1)))

(defund s03-seed-specialized-equations (controls)
  (with-fast-alist controls
    (svexlist-rewrite-top (svexlist-compose *s03-seed-equations* controls))))

(local (defthm s03-seed-reset-equations-evaluate-to-default-words
  (equal (svexlist-eval (s03-seed-specialized-equations *s03-seed-reset-controls*) env) '(1 0 1 0))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-seed-specialized-equations) svexlist-eval-of-cons svexlist-eval-nil
                                       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-seed-reset-binding-keeps-the-saved-input-environment
  (implies (equal (svex-env-lookup "rst_n" env) 0)
    (svex-envs-agree (svexlist-vars *s03-seed-equations*) (append *s03-seed-reset-controls* env) env))
  :hints (("Goal" :in-theory (enable svex-envs-agree svex-env-lookup svex-env-fix)))))

(local (defthmd s03-seed-reset-binding-evaluates-to-zero
  (equal (svex-alist-eval *s03-seed-reset-controls* env) *s03-seed-reset-controls*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-seed-evaluate-reset-specialization
  (implies (equal (svex-env-lookup "rst_n" env) 0)
    (equal (svexlist-eval *s03-seed-equations* env) '(1 0 1 0)))
  :hints (("Goal"
           :use (s03-seed-reset-equations-evaluate-to-default-words s03-seed-reset-binding-keeps-the-saved-input-environment
                 s03-seed-reset-binding-evaluates-to-zero
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-seed-equations*) (env1 (append *s03-seed-reset-controls* env)) (env2 env)))
           :in-theory (union-theories '(s03-seed-specialized-equations return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-compose (:e svex-alist-eval))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-seed-contact-tuple-starts-with-reset
  (equal (svex-env-lookup "rst_n" (pairlis$ *s03-seed-contact-input-keys* inputs))
         (4vec-fix (car inputs)))
  :hints (("Goal" :in-theory (enable pairlis$ svex-env-lookup svex-env-fix)))))

(defthm stories260k-fit03-asserted-source-reset-initializes-the-generator-from-arbitrary-prior-words
  (let* ((edge (s03-source-edge env))
         (inputs (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 edge))))
    (implies (equal (car inputs) 0)
      (equal (s03-measured-paths *s03-sampler-seed-paths* (mv-nth 2 edge)) '(1 0 1 0))))
  :hints (("Goal"
           :use (stories260k-fit03-post-edge-seed-and-rng-words-use-the-measured-inputs
                 (:instance s03-seed-contact-tuple-starts-with-reset
                            (inputs (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-source-edge env)))))
                 (:instance s03-seed-evaluate-reset-specialization
                            (env (pairlis$ *s03-seed-contact-input-keys*
                                           (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-source-edge env)))))))
           :in-theory (union-theories '(s03-seed-clock-contact-values (:e 4vec-fix)) (theory 'minimal-theory))))
  :rule-classes nil)

(fgl::def-fgl-thm stories260k-fit03-source-settings-uses-the-reference-initialization-words
  (implies (unsigned-byte-p 128 seed)
    (let* ((initial (acl2::ts-initial seed))
           (value (svexlist-eval (s03-seed-specialized-equations *s03-seed-settings-controls*)
                                (list (cons "seed_in" seed)))))
      (equal value (append initial initial))))
  :rule-classes nil)
