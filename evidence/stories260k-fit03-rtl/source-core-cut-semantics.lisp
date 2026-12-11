(in-package "SV")
(include-book "source-core-cut-reclose"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-core-cut-reclosure-p (actual shared controller)
  (equal (svex-alist-rewrite-fixpoint actual :count 2)
         (svex-alist-rewrite-fixpoint (svex-alist-compose shared controller) :count 2)))

(defthmd s03-checked-core-reclosure-preserves-evaluation
  (implies (s03-core-cut-reclosure-p actual shared controller)
    (equal (svex-alist-eval actual env)
           (svex-alist-eval shared (append (svex-alist-eval controller env) env))))
  :hints (("Goal"
           :use ((:instance svex-alist-rewrite-fixpoint-correct (x actual) (count 2) (verbosep nil))
                 (:instance svex-alist-rewrite-fixpoint-correct
                            (x (svex-alist-compose shared controller)) (count 2) (verbosep nil))
                 (:instance svex-alist-eval-of-svex-compose (x shared) (subst controller)))
           :in-theory (union-theories '(s03-core-cut-reclosure-p) (theory 'minimal-theory)))))

(defund s03-core-cut-shared-table (delays)
  (nth (if delays 1 0) (car *s03-core-cut-tables*)))

(defund s03-core-actual-shared-table (sampled delays)
  (nth (if delays 3 2) (if sampled (car *s03-core-cut-tables*) (cadr *s03-core-cut-tables*))))

(defund s03-core-controller-table (sampled)
  (nth 4 (if sampled (car *s03-core-cut-tables*) (cadr *s03-core-cut-tables*))))

(local (defthmd s03-both-core-variants-satisfy-the-reclosure-condition
  (s03-core-cut-reclosure-p (s03-core-actual-shared-table sampled delays)
                            (s03-core-cut-shared-table delays) (s03-core-controller-table sampled))
  :hints (("Goal" :cases ((and sampled delays) (and sampled (not delays))
                          (and (not sampled) delays))
           :in-theory (union-theories '((:e s03-core-cut-reclosure-p) s03-core-cut-shared-table
                                       s03-core-actual-shared-table s03-core-controller-table (:e nth))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-both-compiled-cores-evaluate-through-the-shared-datapath
  (equal (svex-alist-eval (s03-core-actual-shared-table sampled delays) env)
         (svex-alist-eval (s03-core-cut-shared-table delays)
                          (append (svex-alist-eval (s03-core-controller-table sampled) env) env)))
  :hints (("Goal"
           :use (s03-both-core-variants-satisfy-the-reclosure-condition
                 (:instance s03-checked-core-reclosure-preserves-evaluation
                            (actual (s03-core-actual-shared-table sampled delays))
                            (shared (s03-core-cut-shared-table delays))
                            (controller (s03-core-controller-table sampled))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defthm stories260k-fit03-compiled-core-datapaths-agree-on-equal-live-inputs
  (let ((shared (s03-core-cut-shared-table delays)))
    (implies (svex-envs-agree (svex-alist-vars shared)
                (append (svex-alist-eval (s03-core-controller-table t) sample-env) sample-env)
                (append (svex-alist-eval (s03-core-controller-table nil) greedy-env) greedy-env))
      (equal (svex-alist-eval (s03-core-actual-shared-table t delays) sample-env)
             (svex-alist-eval (s03-core-actual-shared-table nil delays) greedy-env))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-both-compiled-cores-evaluate-through-the-shared-datapath
                            (sampled t) (env sample-env))
                 (:instance stories260k-fit03-both-compiled-cores-evaluate-through-the-shared-datapath
                            (sampled nil) (env greedy-env)))
           :in-theory (union-theories '(svex-alist-eval-when-envs-agree) (theory 'minimal-theory))))
  :rule-classes nil)
