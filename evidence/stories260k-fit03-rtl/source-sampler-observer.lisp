(in-package "SV")
(include-book "source-service-machine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "centaur/sv/svex/symbolic" :dir :system)

; Compare the upper and lower Boolean functions of both expressions under a
; shared symbolic environment. An empty Boolean mask admits X and Z on every bit.
(defund s03-four-state-equal-p (a b)
  (let* ((xs (list a b)) (vars (svexlist-vars xs)))
    (b* (((mv err pair) (svexlist->a4vecs-for-varlist xs vars nil)))
      (and (not err) (consp pair) (consp (cdr pair)) (equal (car pair) (cadr pair))))))
(local
 (defthmd s03-same-pair-same-aig-value
   (implies (and (consp pair) (consp (cdr pair)) (equal (car pair) (cadr pair)))
     (equal (car (a4veclist-eval pair env)) (cadr (a4veclist-eval pair env))))
   :hints (("Goal" :expand ((a4veclist-eval pair env) (a4veclist-eval (cdr pair) env))))))
(local (include-book "std/lists/intersection" :dir :system))
(local
 (defthmd s03-intersection-subset
   (subsetp-equal (intersection-equal xs ys) xs)
   :hints (("Goal" :use ((:instance acl2::subsetp-equal-of-intersection$-1 (x xs) (y ys)))))))
(local (defthmd s03-unrestricted-four-state-env
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
           :in-theory (theory 'minimal-theory))
          ("Goal'" :in-theory (enable svex-env-check-boolmasks)))))
(defthmd s03-four-state-equal-denotes
  (implies (s03-four-state-equal-p a b)
           (equal (svex-eval a env) (svex-eval b env)))
  :hints (("Goal"
           :use ((:instance svexlist->a4vec-for-varlist-correct
                        (x (list a b)) (vars (svexlist-vars (list a b))) (boolmasks nil))
                 (:instance s03-same-pair-same-aig-value
                   (pair (mv-nth 1 (svexlist->a4vecs-for-varlist (list a b) (svexlist-vars (list a b)) nil)))
                   (env (mv-nth 1 (svexlist->a4vec-aig-env-for-varlist
                                   (list a b) (svexlist-vars (list a b)) nil env)))))
           :expand ((svexlist-eval (list a b) env) (svexlist-eval (list b) env))
           :in-theory (e/d (s03-four-state-equal-p s03-intersection-subset s03-unrestricted-four-state-env)
                       (svexlist-vars-of-cons acl2::intersection$-commutes-under-set-equiv svexlist-vars svexlist-eval svex-eval a4veclist-eval
                        svexlist->a4vecs-for-varlist svexlist->a4vec-aig-env-for-varlist)))
          ))
(defun s03-four-state-list-equal-p (xs ys)
  (if (endp xs) (endp ys)
    (and (consp ys) (s03-four-state-equal-p (car xs) (car ys))
         (s03-four-state-list-equal-p (cdr xs) (cdr ys)))))
(defthmd s03-four-state-list-equal-denotes
  (implies (s03-four-state-list-equal-p xs ys)
           (equal (svexlist-eval xs env) (svexlist-eval ys env)))
  :hints (("Goal" :induct (s03-four-state-list-equal-p xs ys)
           :in-theory (e/d (s03-four-state-equal-denotes svexlist-eval) (s03-four-state-equal-p)))))

(defun s03-service-low-equations (paths)
  (s03-compose-sampler-fields (s03-output-keys paths)
                             (cadr *s03-machine*) *s03-low-clock*))

(defconst *s03-sampler-pre-source-paths*
  '("rst_n" "clear" ("sampler" . "phase") ("sampler" . "row")))

(defconst *s03-sampler-pre-substitution*
  (pairlis$ (append '("rst_n" "clear") (s03-delay-keys '("phase" "row")))
            (s03-service-low-equations *s03-sampler-pre-source-paths*)))

(defconst *s03-sampler-done-composed*
  (with-fast-alist *s03-sampler-pre-substitution*
    (svexlist-rewrite-top (svexlist-compose *s03-done-equations* *s03-sampler-pre-substitution*))))

(defthm stories260k-fit03-source-service-sampler-done-and-busy-are-the-sampler-expressions
  (equal (svexlist-eval (s03-service-low-equations '("done" "sample_busy")) env)
         (svexlist-eval *s03-sampler-done-composed* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-low-equations '("done" "sample_busy")))
                            (ys *s03-sampler-done-composed*)))
           :in-theory (union-theories
                       '((:e s03-service-low-equations) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)

(defconst *s03-service-low-state*
  (with-fast-alist *s03-low-clock*
    (svex-alist-compose (car *s03-machine*) *s03-low-clock*)))

(defun s03-service-high-equations (paths)
  (s03-compose-sampler-fields (s03-output-keys paths) (cadr *s03-machine*)
                             (acons "clk" 1 *s03-service-low-state*)))

(defconst *s03-sampler-token-pre-paths*
  '(("sampler" . "prefix") ("sampler" . "row_data") ("sampler" . "target_work")
    ("sampler" . "row") ("sampler" . "selected")))

(defconst *s03-sampler-token-substitution*
  (pairlis$ (s03-delay-keys '("prefix" "row_data" "target_work" "row" "selected"))
            (s03-service-low-equations *s03-sampler-token-pre-paths*)))

(defconst *s03-sampler-token-composed*
  (with-fast-alist *s03-sampler-token-substitution*
    (svexlist-rewrite-top (svexlist-compose (s03-sampler-pre-equations '("token"))
                                           *s03-sampler-token-substitution*))))

(defthm stories260k-fit03-source-winner-wire-is-the-sampler-token-expression
  (equal (svexlist-eval (s03-service-low-equations '("winner")) env)
         (svexlist-eval *s03-sampler-token-composed* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-low-equations '("winner")))
                            (ys *s03-sampler-token-composed*)))
           :in-theory (union-theories
                       '((:e s03-service-low-equations) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)

(defconst *s03-sampler-seed-paths*
  '(("sampler" . "seed_lo") ("sampler" . "seed_hi")
    ("sampler" . "state_lo") ("sampler" . "state_hi")))

(defconst *s03-sampler-seed-substitution*
  (pairlis$ (append '("rst_n" "clear" "seed_write" "seed_in")
                    (s03-delay-keys (append '("phase" "row") *s03-seed-fields*)))
            (s03-service-low-equations
             (append '("rst_n" "clear" "seed_write" "pending_seed" ("sampler" . "phase")
                       ("sampler" . "row"))
                     *s03-sampler-seed-paths*))))

(defconst *s03-sampler-seed-composed*
  (with-fast-alist *s03-sampler-seed-substitution*
    (svexlist-rewrite-top (svexlist-compose *s03-seed-equations* *s03-sampler-seed-substitution*))))

(defthm stories260k-fit03-source-service-seed-registers-use-the-sampler-next-state-equations
  (equal (svexlist-eval (s03-service-high-equations *s03-sampler-seed-paths*) env)
         (svexlist-eval *s03-sampler-seed-composed* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-high-equations *s03-sampler-seed-paths*))
                            (ys *s03-sampler-seed-composed*)))
           :in-theory (union-theories
                       '((:e s03-service-high-equations) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)
