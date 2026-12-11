(in-package "SV")
(include-book "source-core-parked-during-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-no-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defund s03-core-set-known-contacts (exprs bindings)
  (with-fast-alist bindings
    (svexlist-rewrite-top (svexlist-compose exprs bindings))))

(local (defthmd s03-eval-of-known-core-contact-specialization
  (equal (svexlist-eval (s03-core-set-known-contacts exprs bindings) env)
         (svexlist-eval exprs (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-set-known-contacts return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-binding-an-already-zero-core-contact-does-not-change-queries
  (implies (and (equal (svex-env-lookup key env) 0) (svar-p key))
    (svex-envs-agree keys (acons key 0 env) env))
  :hints (("Goal"
           :in-theory (enable svex-env-lookup-of-cons-split svex-envs-agree-by-witness)))))

(defconst *s03-idle-combinational-paths*
  '(("core" . "live") ("core" . "store") ("core" . "issue")
    ("core" . "bad_issue") ("core" . "bad_result")))

(defconst *s03-idle-gate-common-expressions*
  (append *s03-core-park-live-form*
          (svexlist-compose '((bitand "live" "final_age")) (list (cons "live" (car *s03-core-park-live-form*))))
          (svexlist-compose (list (car *s03-head-mac-gate-equations*)) (list (cons "live" (car *s03-core-park-live-form*))))))

(defconst *s03-idle-gate-expressions*
  (append *s03-idle-gate-common-expressions*
          (with-fast-alist (pairlis$ '("live" "store" "issue") *s03-idle-gate-common-expressions*)
            (svexlist-compose *s03-head-fault-equations*
                              (pairlis$ '("live" "store" "issue") *s03-idle-gate-common-expressions*)))))

(defconst *s03-idle-gate-locals* (svexlist-vars *s03-idle-gate-expressions*))
(defconst *s03-idle-gate-paths* (s03-head-cursor-input-paths *s03-idle-gate-locals*))

(local (defthmd s03-the-core-live-store-and-issue-equations-bind-to-the-physical-inputs
  (s03-pre-probe-cut-p *s03-idle-gate-locals* *s03-idle-gate-paths* *s03-idle-combinational-paths* *s03-idle-gate-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-idle-gates-are-zero-with-a-zero-busy-word
  (equal (s03-core-set-known-contacts *s03-idle-gate-expressions* '(("busy" . 0))) '(0 0 0 0 0))
  :hints (("Goal" :in-theory (union-theories '((:e s03-core-set-known-contacts) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-busy-bit-is-the-idle-gate-binding
  (equal (svex-env-lookup "busy" (pairlis$ *s03-idle-gate-locals* (s03-measured-paths *s03-idle-gate-paths* pre)))
         (s03-head-contact "busy" pre))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-head-contact svex-env-lookup-of-cons-split 4vec-fix-of-4vec)))))

(local (defthmd s03-list-of-zero-input-bindings-evaluates-to-its-zero-words
  (equal (svex-alist-eval '(("busy" . 0)) env) '(("busy" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-evaluating-the-combined-idle-gates-follows-the-measured-zero-busy-bit
  (implies (equal (svex-env-lookup "busy" env) 0)
    (equal (svexlist-eval *s03-idle-gate-expressions* env) '(0 0 0 0 0)))
  :hints (("Goal"
           :use (s03-the-idle-gates-are-zero-with-a-zero-busy-word
                 s03-list-of-zero-input-bindings-evaluates-to-its-zero-words
                 (:instance s03-eval-of-known-core-contact-specialization
                            (exprs *s03-idle-gate-expressions*) (bindings '(("busy" . 0))))
                 (:instance s03-binding-an-already-zero-core-contact-does-not-change-queries
                            (key "busy") (keys (svexlist-vars *s03-idle-gate-expressions*)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-idle-gate-expressions*) (env1 (acons "busy" 0 env)) (env2 env)))
           :in-theory (union-theories '((:e svexlist-vars) (:e svar-p) acons binary-append
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-an-idle-core-suppresses-live-issue-store-and-both-faults-on-the-physical-edge
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-head-contact "busy" pre) 0)
      (equal (s03-measured-paths *s03-idle-combinational-paths* pre) '(0 0 0 0 0))))
  :hints (("Goal"
           :use (s03-the-core-live-store-and-issue-equations-bind-to-the-physical-inputs
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-idle-gate-locals*) (inputs *s03-idle-gate-paths*)
                            (outputs *s03-idle-combinational-paths*) (expressions *s03-idle-gate-expressions*))
                 (:instance s03-evaluating-the-combined-idle-gates-follows-the-measured-zero-busy-bit
                            (env (pairlis$ *s03-idle-gate-locals* (s03-measured-paths *s03-idle-gate-paths* (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-the-measured-busy-bit-is-the-idle-gate-binding)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
