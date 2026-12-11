(in-package "SV")
(include-book "source-head-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-head-fault-keys* '("bad_issue" "bad_result"))

(defun s03-source-head-fault-equations (state)
 (declare (xargs :mode :program :stobjs state))
 (with-local-stobj moddb
   (mv-let (err equations state moddb)
     (with-local-stobj aliases
       (mv-let (err drivers saved state moddb aliases)
         (s03-flatten-source-core *s03-source-loadconfig* state moddb aliases)
         (declare (ignore saved))
         (mv err (s03-lookup-equations *s03-head-fault-keys* drivers) state moddb)))
     (if err (er soft 's03-source-head-fault-equations "Could not load the core fault equations: ~x0" err)
       (value `(defconst *s03-head-fault-equations* ',equations))))))

(make-event (s03-source-head-fault-equations state))

(defconst *s03-head-fault-dependencies* (svexlist-vars *s03-head-fault-equations*))
(defconst *s03-head-fault-input-paths* (s03-head-cursor-input-paths *s03-head-fault-dependencies*))
(defconst *s03-head-fault-output-paths* (s260-child-paths '("core") *s03-head-fault-keys*))

(local (defthmd s03-core-fault-checks-are-the-measured-probes
  (s03-pre-probe-cut-p *s03-head-fault-dependencies* *s03-head-fault-input-paths*
                       *s03-head-fault-output-paths* *s03-head-fault-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(defthmd s03-observed-core-fault-checks-use-the-measured-inputs
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-measured-paths *s03-head-fault-output-paths* pre)
           (svexlist-eval *s03-head-fault-equations*
             (pairlis$ *s03-head-fault-dependencies* (s03-measured-paths *s03-head-fault-input-paths* pre)))))
  :hints (("Goal"
           :use (s03-core-fault-checks-are-the-measured-probes
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-head-fault-dependencies*) (inputs *s03-head-fault-input-paths*)
                            (outputs *s03-head-fault-output-paths*) (expressions *s03-head-fault-equations*)))
           :in-theory (theory 'minimal-theory))))

(defund s03-head-fault-equations-specialized-to (op)
  (svexlist-rewrite-top (svexlist-compose *s03-head-fault-equations* (list (cons "op" op)))))

(local (defthmd s03-fault-equations-are-constant-zero-for-head-operations
  (implies (or (equal op 0) (equal op 6))
    (equal (svexlist-eval (s03-head-fault-equations-specialized-to op) values) '(0 0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-head-fault-equations-specialized-to) svexlist-eval-of-cons
                                       svexlist-eval-nil svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-core-fault-operation-already-known
  (let ((op (svex-env-lookup "op" values)))
    (implies (or (equal op 0) (equal op 6))
      (equal (svex-alist-eval (list (cons "op" op)) values) (list (cons "op" op)))))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux svex-eval)))))

(local (defthmd s03-fault-environment-agrees-with-its-existing-op
  (svex-envs-agree vars (acons "op" (svex-env-lookup "op" values) values) values)
  :hints (("Goal"
           :in-theory (enable svex-envs-agree-by-witness svex-env-lookup svex-env-fix)))))

(local (defthmd s03-bind-the-known-op-without-changing-its-fault-check
  (let ((op (svex-env-lookup "op" values)))
    (implies (or (equal op 0) (equal op 6))
      (equal (svexlist-eval (s03-head-fault-equations-specialized-to op) values)
             (svexlist-eval *s03-head-fault-equations* values))))
  :hints (("Goal"
           :use (s03-core-fault-operation-already-known
                 (:instance s03-fault-environment-agrees-with-its-existing-op
                            (vars (svexlist-vars *s03-head-fault-equations*)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-head-fault-equations*)
                            (env1 (acons "op" (svex-env-lookup "op" values) values)) (env2 values)))
           :in-theory (union-theories '(s03-head-fault-equations-specialized-to
                                       svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose
                                       acons binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-fault-cut-uses-the-measured-op
  (equal (svex-env-lookup "op"
            (pairlis$ *s03-head-fault-dependencies* (s03-measured-paths *s03-head-fault-input-paths* pre)))
         (svex-env-lookup (make-svar :name '("core" . "op")) pre))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths svex-env-lookup svex-env-fix)))))

(defthm stories260k-fit03-the-physical-logit-clear-and-tied-mac-cannot-raise-a-core-fault
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (op (svex-env-lookup (make-svar :name '("core" . "op")) pre)))
    (implies (or (equal op 0) (equal op 6))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use (s03-observed-core-fault-checks-use-the-measured-inputs
                 (:instance s03-the-fault-cut-uses-the-measured-op (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-bind-the-known-op-without-changing-its-fault-check
                            (values (pairlis$ *s03-head-fault-dependencies*
                                      (s03-measured-paths *s03-head-fault-input-paths* (mv-nth 1 (s03-work-edge env))))))
                 (:instance s03-fault-equations-are-constant-zero-for-head-operations
                            (values (pairlis$ *s03-head-fault-dependencies*
                                      (s03-measured-paths *s03-head-fault-input-paths* (mv-nth 1 (s03-work-edge env)))))
                            (op (svex-env-lookup (make-svar :name '("core" . "op")) (mv-nth 1 (s03-work-edge env))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
