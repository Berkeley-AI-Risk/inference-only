(in-package "SV")
(include-book "source-sampled-parked-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-iterative-busy-saved-keys*
  (list (make-svar :name '("core" "divider" . "busy_q") :delay 1)
        (make-svar :name '("core" "root" . "busy_q") :delay 1)))
(defconst *s03-parked-issue-busy-bindings*
  (cons '("rst_n" . 1) (append *s03-parked-observer-busy-binding*
                              (pairlis$ *s03-iterative-busy-saved-keys* '(0 0)))))
(defconst *s03-parked-iterative-post-busy-terms*
  (s03-iterative-high-equations *s03-core-issue-busy-paths*))

(assert-event
 (and (subsetp-equal *s03-iterative-busy-saved-keys* (svex-alist-keys (car *s03-machine*)))
      (subsetp-equal *s03-iterative-busy-saved-keys* (svexlist-vars *s03-parked-iterative-post-busy-terms*))))

(local (defthmd s03-a-parked-core-cannot-restart-either-idle-iterative-engine
  (s03-four-state-list-equal-p
   (s260-specialize-expressions *s03-parked-iterative-post-busy-terms* *s03-parked-issue-busy-bindings*)
   '(0 0))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-parked-core-busy-bindings-keep-both-physical-iterative-engines-idle
  (implies (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
    (equal (s03-iterative-post *s03-core-issue-busy-paths* env) '(0 0)))
  :hints (("Goal"
           :use (s03-a-parked-core-cannot-restart-either-idle-iterative-engine
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-parked-iterative-post-busy-terms*)
                            (bindings *s03-parked-issue-busy-bindings*))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-parked-iterative-post-busy-terms*
                                                               *s03-parked-issue-busy-bindings*))
                            (ys '(0 0))))
           :in-theory (union-theories '(s03-iterative-post (:e s03-iterative-high-equations)
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
