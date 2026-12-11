(in-package "SV")
(include-book "source-head-capture-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defund s03-idle-score-phase-bindings (write)
  (list (cons "rst_n" 1) (cons "clear" 0) (cons "seed_write" 0)
        (s14-old-pin "phase" 0) (cons "score_write" write))))

(local (defconst *s03-idle-score-phase-equation* (list (car *s03-sampler-source-local-next*))))
(local (defconst *s03-idle-score-unwritten-phase*
  (s260-specialize-expressions *s03-idle-score-phase-equation* (s03-idle-score-phase-bindings 0))))
(local (defconst *s03-idle-score-written-phase*
  (s260-specialize-expressions *s03-idle-score-phase-equation* (s03-idle-score-phase-bindings 1))))

(local (defthm s03-an-idle-score-phase-depends-only-on-the-final-index-test
  (and (equal *s03-idle-score-unwritten-phase* '(0))
       (equal (svexlist-vars *s03-idle-score-written-phase*) '("score_index")))
  :hints (("Goal" :in-theory (union-theories '((:e svexlist-vars) (:e equal))
                                            (theory 'minimal-theory))))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-the-idle-sampler-phase-changes-only-on-a-write-to-index-511
  (implies (unsigned-byte-p 9 index)
    (equal (svexlist-eval *s03-idle-score-written-phase* (list (cons "score_index" index)))
           (list (if (equal index 511) 1 0))))
  :rule-classes nil))

(local (defthmd s03-idle-sampler-phase-contact-bindings-match-its-local-clock
  (implies (and (equal (car saved) 0) (s03-released-score-input-p input))
    (s260-binding-agrees-p (s03-idle-score-phase-bindings (car (cddddr input)))
                          (s03-local-sampler-clock-environment saved input rom)))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-idle-score-phase-bindings
                              s03-local-sampler-clock-environment s03-released-score-input-p
                              s14-old-pin svex-env-lookup svex-env-fix pairlis$)))))

(local (defthmd s03-the-score-index-cut-reads-the-input-list-index
  (implies (unsigned-byte-p 9 (cadr (cddddr input)))
    (svex-envs-agree '("score_index")
      (s03-local-sampler-clock-environment saved input rom)
      (list (cons "score_index" (cadr (cddddr input))))))
  :hints (("Goal" :in-theory (enable s03-local-sampler-clock-environment svex-envs-agree
                                     svex-env-lookup svex-env-fix pairlis$)))))

(local (defthmd s03-the-phase-equation-is-the-first-local-sampler-clock-output
  (equal (svexlist-eval *s03-idle-score-phase-equation* (s03-local-sampler-clock-environment saved input rom))
         (list (car (s03-sampler-local-clock saved input rom))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampler-local-clock s03-local-sampler-clock-environment
                                       svexlist-eval-of-cons svexlist-eval-nil car-cons)
                                      (theory 'minimal-theory))))))

(defthmd s03-a-released-sampler-capture-edge-remains-idle-before-the-final-score
  (let ((write (car (cddddr input))) (index (cadr (cddddr input))))
    (implies (and (equal (car saved) 0) (s03-released-score-input-p input)
                  (implies (equal write 1) (unsigned-byte-p 9 index)))
      (equal (car (s03-sampler-local-clock saved input rom))
             (if (and (equal write 1) (equal index 511)) 1 0))))
  :hints (("Goal"
           :cases ((equal (car (cddddr input)) 1))
           :use (s03-idle-sampler-phase-contact-bindings-match-its-local-clock
                 s03-an-idle-score-phase-depends-only-on-the-final-index-test
                 (:instance s03-the-idle-sampler-phase-changes-only-on-a-write-to-index-511
                            (index (cadr (cddddr input))))
                 s03-the-score-index-cut-reads-the-input-list-index
                 s03-the-phase-equation-is-the-first-local-sampler-clock-output
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-idle-score-phase-equation*)
                            (bindings (s03-idle-score-phase-bindings (car (cddddr input))))
                            (env (s03-local-sampler-clock-environment saved input rom)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-idle-score-written-phase*)
                            (env1 (s03-local-sampler-clock-environment saved input rom))
                            (env2 (list (cons "score_index" (cadr (cddddr input)))))))
           :in-theory (union-theories '(s03-released-score-input-p (:e s03-idle-score-phase-bindings)
                                       (:e s260-specialize-expressions) svexlist-eval-of-cons svexlist-eval-nil
                                       svex-eval-of-quoted car-cons cons-equal (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
