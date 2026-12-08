(in-package "SV")
(include-book "source-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svex/symbolic" :dir :system)

; Compare the upper and lower Boolean functions of both expressions under a
; shared symbolic environment. An empty Boolean mask admits X and Z on every bit.
(defund s260-four-state-equal-p (a b)
  (let* ((xs (list a b)) (vars (svexlist-vars xs)))
    (b* (((mv err pair) (svexlist->a4vecs-for-varlist xs vars nil)))
      (and (not err) (consp pair) (consp (cdr pair)) (equal (car pair) (cadr pair))))))
(local
 (defthmd s260-same-pair-same-aig-value
   (implies (and (consp pair) (consp (cdr pair)) (equal (car pair) (cadr pair)))
     (equal (car (a4veclist-eval pair env)) (cadr (a4veclist-eval pair env))))
   :hints (("Goal" :expand ((a4veclist-eval pair env) (a4veclist-eval (cdr pair) env))))))
(local (include-book "std/lists/intersection" :dir :system))
(local
 (defthmd s260-intersection-subset
   (subsetp-equal (intersection-equal xs ys) xs)
   :hints (("Goal" :use ((:instance acl2::subsetp-equal-of-intersection$-1 (x xs) (y ys)))))))
(local (defthmd s260-unrestricted-four-state-env
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
           :in-theory (theory 'minimal-theory))
          ("Goal'" :in-theory (enable svex-env-check-boolmasks)))))
(defthmd s260-four-state-equal-denotes
  (implies (s260-four-state-equal-p a b)
           (equal (svex-eval a env) (svex-eval b env)))
  :hints (("Goal"
           :use ((:instance svexlist->a4vec-for-varlist-correct
                        (x (list a b)) (vars (svexlist-vars (list a b))) (boolmasks nil))
                 (:instance s260-same-pair-same-aig-value
                   (pair (mv-nth 1 (svexlist->a4vecs-for-varlist (list a b) (svexlist-vars (list a b)) nil)))
                   (env (mv-nth 1 (svexlist->a4vec-aig-env-for-varlist
                                   (list a b) (svexlist-vars (list a b)) nil env)))))
           :expand ((svexlist-eval (list a b) env) (svexlist-eval (list b) env))
           :in-theory (e/d (s260-four-state-equal-p s260-intersection-subset s260-unrestricted-four-state-env)
                       (svexlist-vars-of-cons acl2::intersection$-commutes-under-set-equiv svexlist-vars svexlist-eval svex-eval a4veclist-eval
                        svexlist->a4vecs-for-varlist svexlist->a4vec-aig-env-for-varlist)))
          ))
(defun s260-four-state-list-equal-p (xs ys)
  (if (endp xs) (endp ys)
    (and (consp ys) (s260-four-state-equal-p (car xs) (car ys))
         (s260-four-state-list-equal-p (cdr xs) (cdr ys)))))
(defthmd s260-four-state-list-equal-denotes
  (implies (s260-four-state-list-equal-p xs ys)
           (equal (svexlist-eval xs env) (svexlist-eval ys env)))
  :hints (("Goal" :induct (s260-four-state-list-equal-p xs ys)
           :in-theory (e/d (s260-four-state-equal-denotes svexlist-eval) (s260-four-state-equal-p)))))

(defun s260-projected-paths-known-p (paths table)
  (if (endp paths) t
    (and (svex-lookup (make-svar :name (car paths)) table)
         (s260-projected-paths-known-p (cdr paths) table))))
(defun s260-port-rhses (paths table)
  (if (endp paths) nil
    (cons (svex-lookup (make-svar :name (car paths)) table)
          (s260-port-rhses (cdr paths) table))))
(defun s260-port-values (paths snapshot)
  (if (endp paths) nil
    (cons (svex-env-lookup (make-svar :name (car paths)) snapshot)
          (s260-port-values (cdr paths) snapshot))))
(defthmd s260-projected-expressions-denote
  (implies (s260-projected-paths-known-p paths table)
    (equal (svexlist-eval (s260-port-rhses paths table) env)
           (s260-port-values paths (svex-alist-eval table env))))
  :hints (("Goal" :induct (len paths)
           :in-theory (enable s260-port-values s260-port-rhses svexlist-eval
                              s260-projected-paths-known-p))))
(defthmd s260-projected-arity
  (equal (len (s260-port-rhses paths table)) (len paths)))
(defthmd s260-local-environment-values
  (implies (and (svarlist-p keys) (equal (len keys) (len vals)))
    (equal (svex-alist-eval (pairlis$ keys vals) env)
           (pairlis$ keys (svexlist-eval vals env))))
  :hints (("Goal" :induct (pairlis$ keys vals)
                  :in-theory (enable pairlis$ svex-alist-eval svexlist-eval svarlist-p))))
(defund s260-specialize-expressions (xs bindings)
  (with-fast-alist bindings (svexlist-rewrite-top (svexlist-compose xs bindings))))
(defthmd s260-specialized-expressions-denote
  (implies (s260-binding-agrees-p bindings env)
    (equal (svexlist-eval (s260-specialize-expressions xs bindings) env)
           (svexlist-eval xs env)))
  :hints (("Goal" :in-theory (enable s260-specialize-expressions
                                   s260-known-bindings-evaluate s260-agreeing-bindings-equivalent))))
(defthmd s260-substitution-preserves-shared-terms
  (equal (svexlist-subst-memo exprs bindings) (svexlist-subst exprs bindings)))

(defund s260-projected-circuit-okp (outputs inputs locals exprs table pins)
  (let* ((observed (svexlist-rewrite-top (s260-port-rhses outputs table)))
         (bindings (pairlis$ locals (s260-port-rhses inputs table)))
         (expected (with-fast-alist bindings
                     (svexlist-rewrite-top (svexlist-subst-memo exprs bindings)))))
    (and (svarlist-p locals) (equal (len locals) (len inputs))
         (subsetp-equal (svexlist-vars exprs) locals)
         (s260-projected-paths-known-p outputs table)
         (s260-projected-paths-known-p inputs table)
         (s260-four-state-list-equal-p (s260-specialize-expressions observed pins)
                                       (s260-specialize-expressions expected pins)))))
(defthmd s260-projected-circuit-denotes
  (implies (and (s260-projected-circuit-okp outputs inputs locals exprs table pins)
                (s260-binding-agrees-p pins env))
    (let ((snapshot (svex-alist-eval table env)))
      (equal (s260-port-values outputs snapshot)
             (svexlist-eval exprs (pairlis$ locals (s260-port-values inputs snapshot))))))
  :hints (("Goal"
    :use ((:instance s260-four-state-list-equal-denotes
           (xs (s260-specialize-expressions (svexlist-rewrite-top (s260-port-rhses outputs table)) pins))
           (ys (s260-specialize-expressions
                (svexlist-rewrite-top (svexlist-subst exprs (pairlis$ locals (s260-port-rhses inputs table)))) pins))))
    :in-theory (union-theories '(s260-projected-circuit-okp return-last
             s260-specialized-expressions-denote svexlist-rewrite-top-correct
             s260-substitution-preserves-shared-terms svexlist-eval-of-svexlist-subst s260-projected-expressions-denote
             s260-local-environment-values s260-projected-arity)
             (theory 'minimal-theory)))))

(defthmd s260-driving-low-clock
  (s260-binding-agrees-p '(("clk" . 0)) (s260-driving-env prior 0 rst rx fixed))
  :hints (("Goal" :in-theory (enable s260-driving-env s260-binding-agrees-p svex-env-lookup))))

(defun s260-binary-fields-p (widths vals)
  (if (endp widths) (null vals)
    (and (consp vals) (unsigned-byte-p (car widths) (car vals))
         (s260-binary-fields-p (cdr widths) (cdr vals)))))
