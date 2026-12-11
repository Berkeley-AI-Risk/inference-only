(in-package "SV")
(include-book "source-core-closed-overlay"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-normalized-closed-core-check-denotes-equal-four-state-values
  (implies (s03-check-normalized-closed-core-overlay left right)
    (equal (svexlist-eval left env) (svexlist-eval right env)))
  :hints (("Goal"
           :use ((:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (svexlist-rewrite-fixpoint left :count 3))
                            (bs (svexlist-rewrite-fixpoint right :count 3)))
                 (:instance svexlist-rewrite-fixpoint-correct (x left) (count 3) (verbosep nil))
                 (:instance svexlist-rewrite-fixpoint-correct (x right) (count 3) (verbosep nil)))
           :in-theory (union-theories '(s03-check-normalized-closed-core-overlay)
                                      (theory 'minimal-theory))))))

(defund s03-closed-core-transition (sampled)
  (if sampled (car *s03-machine*) (car (s260-machine))))

(local (defthmd s03-both-checked-standalone-transitions-match-their-project-and-bind-substitutions
  (and (s03-core-clock-composition-checked-p (nth 5 (s03-closed-core-overlay sampled))
           (s03-closed-core-transition sampled) (caddr (s03-closed-core-overlay sampled)))
       (s03-core-clock-composition-checked-p (nth 3 (s03-closed-core-overlay sampled))
           (nth 4 (s03-closed-core-overlay sampled)) (cadr (s03-closed-core-overlay sampled))))
  :hints (("Goal" :cases (sampled)
           :in-theory (union-theories '((:e s03-core-clock-composition-checked-p)
                                        s03-closed-core-transition s03-closed-core-overlay
                                        (:e s260-machine) (:e nth) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-checked-controller-substitution-denotes-its-evaluated-bindings
  (implies (s03-core-clock-composition-checked-p xs bindings composed)
    (equal (svexlist-eval composed env) (svexlist-eval xs (svex-alist-eval bindings env))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-clock-composition-checked-p svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-actual-service-step-evaluates-the-bound-closed-core-for-either-source-variant
  (equal (s03-closed-core-states-for-variant sampled (svex-alist-eval (s03-closed-core-transition sampled) env))
         (svexlist-eval (nth 3 (s03-closed-core-overlay sampled)) (s03-standalone-core-entering-environment sampled env)))
  :hints (("Goal"
           :cases (sampled)
           :use (stories260k-fit03-both-compiled-core-overlays-check-all-1759-standalone-transition-equations
                 s03-both-checked-standalone-transitions-match-their-project-and-bind-substitutions
                 (:instance s03-a-normalized-closed-core-check-denotes-equal-four-state-values
                            (left (cadr (s03-closed-core-overlay sampled))) (right (caddr (s03-closed-core-overlay sampled))))
                 (:instance s03-a-checked-controller-substitution-denotes-its-evaluated-bindings
                            (xs (nth 5 (s03-closed-core-overlay sampled))) (bindings (s03-closed-core-transition sampled))
                            (composed (caddr (s03-closed-core-overlay sampled))))
                 (:instance s03-a-checked-controller-substitution-denotes-its-evaluated-bindings
                            (xs (nth 3 (s03-closed-core-overlay sampled))) (bindings (nth 4 (s03-closed-core-overlay sampled)))
                            (composed (cadr (s03-closed-core-overlay sampled)))))
           :in-theory (union-theories '(s03-closed-core-states-for-variant s03-standalone-core-entering-environment
                                        s03-closed-core-overlay (:e nth) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
