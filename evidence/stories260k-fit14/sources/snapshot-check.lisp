(in-package "SV")
(include-book "board-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svex/symbolic" :dir :system)
(include-book "centaur/aig/aig-sat" :dir :system)
(local (include-book "std/lists/intersection" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
; Each concrete one-bit miter is compiled by the proved SVEX four-value AIG
; translator. ACL2's checker validates CaDiCaL's LRAT refutation.
(defun s14-snapshot-miter-aig (term bools)
 (b* ((xs (list term)) (vars (svexlist-vars xs))
      ((mv err vecs) (svexlist->a4vecs-for-varlist xs vars bools))
      (up (a4vec->upper (car vecs))) (lo (a4vec->lower (car vecs))))
  (if (and (not err) (consp vecs) (equal up lo) (equal (cdr up) '(nil)))
      (mv nil (car up))
    (if (and (not err) (consp vecs) (equal up lo) (or (equal up '(nil)) (equal up nil)))
        (mv nil nil)
      (mv :not-a-boolean-bit nil)))))
(defun s14-snapshot-aig-clauses (aig)
 (b* (((acl2::local-stobjs aignet::sat-lits aignet::aignet) (mv formula aignet::sat-lits aignet::aignet))
      ((mv formula & & aignet::sat-lits aignet::aignet)
       (aignet::aig->cnf aig aignet::sat-lits aignet::aignet)))
   (mv formula aignet::sat-lits aignet::aignet)))
(defun s14-snapshot-proof-of-clauses (formula proof)
 (or (satlink::trivial-unsat-p formula)
     (lrat::lrat-refutation-p$ proof (satlink::formula-to-lrat-formula formula 1))))
(local (defthm s14-snapshot-refuted-clauses
 (implies (s14-snapshot-proof-of-clauses formula proof)
          (not (equal (satlink::eval-formula formula env) 1)))
 :hints (("Goal" :use ((:instance lrat::main-theorem
                           (lrat::proof proof) (lrat::formula (satlink::formula-to-lrat-formula formula 1)))
                          (:instance lrat::satisfiable-suff
                           (lrat::assignment (satlink::env$-to-lrat-assignment (+ 1 (satlink::max-index-formula formula)) env))
                           (lrat::formula (satlink::formula-to-lrat-formula formula 1))))
             :in-theory (e/d (s14-snapshot-proof-of-clauses satlink::trivial-unsat-p-correct)
                             (lrat::lrat-refutation-p$)))) :rule-classes nil))
(defthmd s14-snapshot-lrat-excludes-every-aig-model
 (implies (s14-snapshot-proof-of-clauses (s14-snapshot-aig-clauses aig) proof)
          (not (acl2::aig-eval aig env)))
 :hints (("Goal" :use ((:instance aignet::aig-satisfying-assign-induces-aig->cnf-satisfying-assign
          (acl2::aig aig) (acl2::env env) (aignet::gatesimp (aignet::default-gatesimp))
          (aignet::transform-config nil) (aignet::sat-lits (aignet::create-sat-lits))
          (aignet::aignet (acl2::create-aignet)) (aignet::cnf-vals nil))
      (:instance s14-snapshot-refuted-clauses
         (formula (s14-snapshot-aig-clauses aig)) (env
         (aignet::satisfying-assign-for-env env
          (mv-nth 2 (aignet::aig->cnf aig (aignet::create-sat-lits) (acl2::create-aignet)))
          (mv-nth 3 (aignet::aig->cnf aig (aignet::create-sat-lits) (acl2::create-aignet)))
          (mv-nth 4 (aignet::aig->cnf aig (aignet::create-sat-lits) (acl2::create-aignet))) nil))))
  :in-theory (e/d (s14-snapshot-aig-clauses) (aignet::aig->cnf-fn s14-snapshot-proof-of-clauses)))) )
(defun s14-snapshot-collect-lrat (formula)
 (declare (xargs :mode :program))
 (if (satlink::trivial-unsat-p formula) nil
  (b* (((acl2::local-stobjs satlink::env$) (mv proof satlink::env$))
       ((mv status satlink::env$ proof) (satlink::satlink-run (s14-checked-config) formula satlink::env$))
       ((unless (eq status :unsat))
        (prog2$ (er hard? 's14-snapshot-collect-lrat "Board/region equation is not proved, solver returned ~x0" status)
                (mv nil satlink::env$))))
    (mv proof satlink::env$))))
(defun s14-snapshot-verified-proof (term bools proof)
 (b* (((mv err aig) (s14-snapshot-miter-aig term bools)))
  (and (not err) (or (not aig) (s14-snapshot-proof-of-clauses (s14-snapshot-aig-clauses aig) proof)))))
(local (defthm s14-snapshot-all-vars-suffice
 (subsetp-equal (intersection-equal keys other) keys)
 :hints (("Goal" :in-theory (enable acl2::subsetp-intersection-equal)))))
(local (defthm s14-snapshot-aig-zero-value
 (implies (and (equal (a4vec->upper v) (a4vec->lower v))
      (or (and (equal (cdr (a4vec->upper v)) '(nil)) (not (acl2::aig-eval (car (a4vec->upper v)) en)))
          (equal (a4vec->upper v) '(nil)) (equal (a4vec->upper v) nil)))
   (equal (a4vec-eval v en) 0))
 :hints (("Goal" :expand ((aig-list->s (a4vec->lower v) en)) :in-theory (enable a4vec-eval aig-list->s gl::first/rest/end gl::scdr gl::s-endp gl::bool->sign bool->bit)))))
(local (defthm s14-snapshot-head-of-aig-evaluation
 (implies (consp rows) (equal (car (a4veclist-eval rows en)) (a4vec-eval (car rows) en)))
 :hints (("Goal" :expand (a4veclist-eval rows en)))))
(local (defthm s14-snapshot-single-aig-eval-transfer
 (implies (and (consp rows) (equal (a4veclist-eval rows en) (list word))
               (equal (a4vec-eval (car rows) en) 0)) (equal word 0)) :rule-classes nil
 :hints (("Goal" :use s14-snapshot-head-of-aig-evaluation :in-theory (disable a4veclist-eval a4vec-eval)))))
(defthmd s14-snapshot-verified-miter-is-zero-for-every-board-state
 (implies (and (s14-snapshot-verified-proof term bools proof)
               (svar-boolmasks-p bools) (svex-env-boolmasks-ok env bools))
          (equal (svex-eval term env) 0))
 :hints (("Goal" :use ((:instance svexlist->a4vec-for-varlist-correct
                        (x (list term)) (vars (svexlist-vars (list term))) (boolmasks bools))
      (:instance s14-snapshot-lrat-excludes-every-aig-model
         (aig (mv-nth 1 (s14-snapshot-miter-aig term bools)))
         (env (mv-nth 1 (svexlist->a4vec-aig-env-for-varlist (list term) (svexlist-vars (list term)) bools env))))
      (:instance s14-snapshot-single-aig-eval-transfer
         (word (svex-eval term env))
         (rows (mv-nth 1 (svexlist->a4vecs-for-varlist (list term) (svexlist-vars (list term)) bools)))
         (en (mv-nth 1 (svexlist->a4vec-aig-env-for-varlist (list term) (svexlist-vars (list term)) bools env))))
      (:instance s14-snapshot-aig-zero-value
         (v (car (mv-nth 1 (svexlist->a4vecs-for-varlist (list term) (svexlist-vars (list term)) bools))))
         (en (mv-nth 1 (svexlist->a4vec-aig-env-for-varlist (list term) (svexlist-vars (list term)) bools env)))))
   :in-theory (e/d (s14-snapshot-verified-proof s14-snapshot-miter-aig a4veclist-eval svexlist-eval)
                  (a4vec-eval svexlist-vars svexlist->a4vecs-for-varlist svexlist->a4vec-aig-env-for-varlist
                   acl2::aig-sat-fn s14-snapshot-aig-zero-value svexlist->a4vec-for-varlist-correct
                   s14-snapshot-lrat-excludes-every-aig-model s14-snapshot-proof-of-clauses s14-snapshot-aig-clauses))
   :do-not-induct t)))
