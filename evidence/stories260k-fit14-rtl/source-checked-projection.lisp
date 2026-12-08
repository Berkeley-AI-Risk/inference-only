(in-package "SV")
(include-book "source-internal-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "centaur/aig/aig-sat" :dir :system)

; Obtain an independently checkable proof of Boolean equivalence. The SAT
; solver supplies LRAT data. The certificate theorem only uses the ACL2
; definition of the LRAT checker and the verified AIG-to-CNF translation.
(defund s260-equality-cnf (aig)
  (b* (((acl2::local-stobjs aignet::sat-lits aignet::aignet) (mv cnf aignet::sat-lits aignet::aignet))
       ((mv cnf & & aignet::sat-lits aignet::aignet) (aignet::aig->cnf aig aignet::sat-lits aignet::aignet)))
    (mv cnf aignet::sat-lits aignet::aignet)))
(defund s260-aig-refutation-p (aig proof)
  (lrat::lrat-refutation-p$ proof (satlink::formula-to-lrat-formula (s260-equality-cnf aig) 1)))
(defthm s260-lrat-rules-out-true-cnf
  (implies (lrat::lrat-refutation-p$ proof (satlink::formula-to-lrat-formula cnf 1))
           (not (equal (satlink::eval-formula cnf vals) 1)))
  :hints (("Goal" :use ((:instance lrat::main-theorem (lrat::proof proof) (lrat::formula (satlink::formula-to-lrat-formula cnf 1)))
               (:instance lrat::satisfiable-suff (lrat::formula (satlink::formula-to-lrat-formula cnf 1))
                 (lrat::assignment (satlink::env$-to-lrat-assignment (1+ (satlink::max-index-formula cnf)) vals))))
           :in-theory (disable lrat::lrat-refutation-p$ satlink::eval-formula satlink::formula-to-lrat-formula
                               lrat::formula-truep satlink::env$-to-lrat-assignment))) :rule-classes nil)
(defthmd s260-first-of-values (equal (mv-nth 0 x) (car x)) :hints (("Goal" :in-theory (enable mv-nth))))
(defthm s260-checked-refutation-excludes-aig
  (implies (s260-aig-refutation-p aig proof) (not (acl2::aig-eval aig env)))
  :hints (("Goal" :use ((:instance aignet::aig-satisfying-assign-induces-aig->cnf-satisfying-assign
               (aignet::aig aig) (aignet::env env) (aignet::sat-lits (aignet::create-sat-lits))
               (aignet::aignet nil) (aignet::transform-config nil)
               (aignet::gatesimp (aignet::default-gatesimp)) (aignet::cnf-vals nil))
           (:instance s260-lrat-rules-out-true-cnf (cnf (s260-equality-cnf aig))
               (vals (aignet::satisfying-assign-for-env env
                    (mv-nth 2 (aignet::aig->cnf aig (aignet::create-sat-lits) nil))
                    (mv-nth 3 (aignet::aig->cnf aig (aignet::create-sat-lits) nil))
                    (mv-nth 4 (aignet::aig->cnf aig (aignet::create-sat-lits) nil)) nil))))
          :in-theory (union-theories '(s260-aig-refutation-p s260-equality-cnf s260-first-of-values car-cons cdr-cons
                           return-last) (theory 'minimal-theory)))) :rule-classes nil)
(defund s260-vector-mismatch (x y) (acl2::aig-not (car (a4vec->upper (a4vec-=== x y)))))
(defthmd s260-vector-mismatch-denotes
  (equal (acl2::aig-eval (s260-vector-mismatch x y) env)
         (not (equal (a4vec-eval x env) (a4vec-eval y env))))
  :hints (("Goal" :in-theory (enable s260-vector-mismatch a4vec-=== a4vec-eval))))
(defund s260-comparison-witness (a b)
  (b* ((xs (list a b)) ((mv err pair) (svexlist->a4vecs-for-varlist xs (svexlist-vars xs) nil)))
    (and (not err) (consp pair) (consp (cdr pair)) (list (s260-vector-mismatch (car pair) (cadr pair))))))
(defund s260-checked-equality-p (a b proof)
  (let ((w (s260-comparison-witness a b))) (and (consp w) (s260-aig-refutation-p (car w) proof))))

(local (include-book "std/lists/intersection" :dir :system))
(local (defthmd s260-comparison-intersection
  (subsetp-equal (intersection-equal xs ys) xs)
  :hints (("Goal" :use ((:instance acl2::subsetp-equal-of-intersection$-1 (x xs) (y ys)))))))
(local (defthmd s260-comparison-unrestricted
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil))) :in-theory (theory 'minimal-theory))
          ("Goal'" :in-theory (enable svex-env-check-boolmasks)))))
(defthmd s260-certified-symbolic-pair-denotes
  (implies (and (consp pair) (consp (cdr pair)) (s260-aig-refutation-p (s260-vector-mismatch (car pair) (cadr pair)) proof))
    (equal (car (a4veclist-eval pair env)) (cadr (a4veclist-eval pair env))))
  :hints (("Goal" :use ((:instance s260-checked-refutation-excludes-aig (aig (s260-vector-mismatch (car pair) (cadr pair)))))
           :expand ((a4veclist-eval pair env) (a4veclist-eval (cdr pair) env))
           :in-theory (union-theories '(s260-vector-mismatch-denotes car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-lrat-svex-equality
  (implies (s260-checked-equality-p a b proof) (equal (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :use ((:instance svexlist->a4vec-for-varlist-correct (x (list a b)) (vars (svexlist-vars (list a b))) (boolmasks nil))
              (:instance s260-certified-symbolic-pair-denotes (pair (mv-nth 1 (svexlist->a4vecs-for-varlist (list a b) (svexlist-vars (list a b)) nil)))
                  (env (mv-nth 1 (svexlist->a4vec-aig-env-for-varlist (list a b) (svexlist-vars (list a b)) nil env)))))
           :expand ((svexlist-eval (list a b) env) (svexlist-eval (list b) env))
           :in-theory (e/d (s260-checked-equality-p s260-comparison-witness s260-comparison-intersection s260-comparison-unrestricted)
                           (svexlist-vars-of-cons acl2::intersection$-commutes-under-set-equiv svexlist-vars svexlist-eval svex-eval
                            a4veclist-eval s260-aig-refutation-p s260-vector-mismatch svexlist->a4vecs-for-varlist svexlist->a4vec-aig-env-for-varlist)))))
(defun s260-get-cnf-proof (formula)
  (b* (((acl2::local-stobjs satlink::env$) (mv status proof satlink::env$))
       ((mv status satlink::env$ proof) (satlink::satlink-run (s14-checked-config) formula satlink::env$)))
    (mv status proof satlink::env$)))
(defun s260-lrat-equality-event (name a b)
  (declare (xargs :mode :program))
  (b* ((w (s260-comparison-witness a b)) ((unless (consp w)) (er hard? 's260-lrat-equality-event "Cannot compile comparison."))
       ((mv status proof) (s260-get-cnf-proof (s260-equality-cnf (car w))))
       ((unless (eq status :unsat)) (er hard? 's260-lrat-equality-event "Equality check returned ~x0." status)))
     `(defconst ,name ',proof)))

(defund s260-single-port-comparison (output inputs locals expr table pins)
  (let* ((actual (svexlist-rewrite-top (s260-port-rhses (list output) table)))
         (bindings (pairlis$ locals (s260-port-rhses inputs table)))
         (expected (with-fast-alist bindings (svexlist-rewrite-top (svexlist-subst-memo (list expr) bindings)))))
    (list (car (s260-specialize-expressions actual pins)) (car (s260-specialize-expressions expected pins)))))
(defund s260-single-port-valid (output inputs locals expr table pins proof)
  (let ((pair (s260-single-port-comparison output inputs locals expr table pins)))
    (and (svarlist-p locals) (equal (len locals) (len inputs)) (subsetp-equal (svexlist-vars (list expr)) locals)
         (s260-projected-paths-known-p (list output) table) (s260-projected-paths-known-p inputs table)
         (s260-checked-equality-p (car pair) (cadr pair) proof))))
(defthmd s260-eval-first-in-singleton
  (implies (consp xs) (equal (svex-eval (car xs) env) (car (svexlist-eval xs env))))
  :hints (("Goal" :expand ((svexlist-eval xs env)))))
(defthmd s260-specialization-keeps-list-size
  (equal (len (s260-specialize-expressions xs pins)) (len xs))
  :hints (("Goal" :in-theory (enable s260-specialize-expressions))))
(defthmd s260-first-eval-of-length-one
  (implies (equal (len xs) 1) (equal (svex-eval (car xs) env) (car (svexlist-eval xs env))))
  :hints (("Goal" :cases ((consp xs)) :in-theory (enable s260-eval-first-in-singleton))))
(defthmd s260-len-rewrite-then-specialize
  (equal (len (s260-specialize-expressions (svexlist-rewrite-top xs) pins)) (len xs))
  :hints (("Goal" :in-theory (enable s260-specialization-keeps-list-size))))
(defthmd s260-substitution-keeps-expression-count
  (equal (len (svexlist-subst xs binds)) (len xs))
  :hints (("Goal" :induct (len xs) :in-theory (enable svexlist-subst))))
(defthmd s260-specialized-single-port-denotes
  (implies (and (s260-single-port-valid output inputs locals expr table pins proof) (s260-binding-agrees-p pins env))
    (let ((pre (svex-alist-eval table env)))
      (equal (svex-env-lookup (make-svar :name output) pre)
             (svex-eval expr (pairlis$ locals (s260-port-values inputs pre))))))
  :hints (("Goal" :use ((:instance s260-lrat-svex-equality
                  (a (car (s260-single-port-comparison output inputs locals expr table pins)))
                  (b (cadr (s260-single-port-comparison output inputs locals expr table pins)))))
           :in-theory (e/d (s260-substitution-keeps-expression-count s260-single-port-valid s260-single-port-comparison s260-eval-first-in-singleton
                            s260-first-eval-of-length-one s260-len-rewrite-then-specialize s260-specialization-keeps-list-size s260-specialized-expressions-denote
                            s260-projected-expressions-denote s260-substitution-preserves-shared-terms
                            s260-local-environment-values s260-projected-arity s260-port-values)
                           (s260-specialize-expressions s260-checked-equality-p s260-port-rhses s260-projected-paths-known-p
                            svexlist-rewrite-top svexlist-compose svexlist-subst svexlist-subst-memo svex-eval svexlist-eval pairlis$))
           :do-not-induct t)))

(defund s260-register-comparison (output inputs locals expr table next)
  (let* ((actual (s260-raised-expressions (s260-port-rhses (list output) table) next))
         (bindings (pairlis$ locals (s260-port-rhses inputs table)))
         (expected (with-fast-alist bindings (svexlist-rewrite-top (svexlist-subst-memo (list expr) bindings)))) (pins '(("clk" . 0))))
    (list (car (s260-specialize-expressions actual pins)) (car (s260-specialize-expressions expected pins)))))
(defund s260-register-comparison-okp (output inputs locals expr table next proof)
  (let ((pair (s260-register-comparison output inputs locals expr table next)))
    (and (svarlist-p locals) (equal (len locals) (len inputs)) (subsetp-equal (svexlist-vars (list expr)) locals)
         (s260-projected-paths-known-p (list output) table) (s260-projected-paths-known-p inputs table)
         (s260-checked-equality-p (car pair) (cadr pair) proof))))
(defthmd s260-raise-keeps-count
  (equal (len (s260-raised-expressions xs next)) (len xs))
  :hints (("Goal" :in-theory (enable s260-raised-expressions s260-substitution-preserves-shared-terms
               s260-substitution-keeps-expression-count s260-specialization-keeps-list-size))))
(defthmd s260-register-comparison-denotes
  (implies (and (s260-register-comparison-okp output inputs locals expr table next proof) (4vec-p rst) (4vec-p rx))
    (let* ((lo (s260-driving-env prior 0 rst rx fixed)) (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed)))
      (equal (svex-env-lookup (make-svar :name output) (svex-alist-eval table hi))
             (svex-eval expr (pairlis$ locals (s260-port-values inputs (svex-alist-eval table lo)))))))
  :hints (("Goal" :use (s260-driving-low-clock (:instance s260-lrat-svex-equality
                  (env (s260-driving-env prior 0 rst rx fixed))
                  (a (car (s260-register-comparison output inputs locals expr table next)))
                  (b (cadr (s260-register-comparison output inputs locals expr table next)))))
           :in-theory (e/d (s260-register-comparison-okp s260-register-comparison s260-raise-keeps-count
                            s260-raised-expressions-denote s260-first-eval-of-length-one s260-len-rewrite-then-specialize
                            s260-specialization-keeps-list-size s260-substitution-keeps-expression-count s260-specialized-expressions-denote
                            s260-projected-expressions-denote s260-substitution-preserves-shared-terms s260-local-environment-values
                            s260-projected-arity s260-port-values)
                           (s260-specialize-expressions s260-raised-expressions s260-checked-equality-p s260-port-rhses s260-projected-paths-known-p
                            s260-driving-env svexlist-rewrite-top svexlist-compose svexlist-subst svexlist-subst-memo svex-eval svexlist-eval pairlis$))
           :do-not-induct t)))
(defthmd s260-checked-instrumented-combinational-port
  (implies (s260-single-port-valid output inputs locals expr (s260-instrumented-ports) '(("clk" . 0)) proof)
    (let ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
      (equal (svex-env-lookup (make-svar :name output) pre)
             (svex-eval expr (pairlis$ locals (s260-port-values inputs pre))))))
  :hints (("Goal" :use ((:instance s260-specialized-single-port-denotes (table (s260-instrumented-ports))
                       (pins '(("clk" . 0))) (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed)))
                        (:instance s260-driving-low-clock (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
