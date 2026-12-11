(in-package "SV")
(include-book "source-receiver-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-rx-width-equations (fields keys)
  (if (endp fields) nil
    (cons (svex-call 'concat (list (cadar fields) (car keys) 0))
          (s03-rx-width-equations (cdr fields) (cdr keys)))))

(defconst *s03-rx-saved-state-expressions*
  (s03-rx-width-equations *s14-rx-fields* (s03-delay-keys *s03-rx-contact-paths*)))

(defconst *s03-rx-released-pre-expressions*
  (svexlist-rewrite-top
   (svexlist-compose (s03-service-low-equations *s03-rx-contact-paths*) '(("rst_n" . 1)))))

(local (defthmd s03-released-eq-denotes
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose xs '(("rst_n" . 1)))) env)
         (svexlist-eval xs (acons "rst_n" 1 env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(defthmd s03-released-source-rx-before-rise-is-the-delay-state
  (equal (svexlist-eval (s03-service-low-equations *s03-rx-contact-paths*)
                        (acons "rst_n" 1 env))
         (svexlist-eval *s03-rx-saved-state-expressions* env))
  :hints (("Goal"
           :use ((:instance s03-released-eq-denotes
                            (xs (s03-service-low-equations *s03-rx-contact-paths*)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs *s03-rx-released-pre-expressions*)
                            (ys *s03-rx-saved-state-expressions*)))
           :in-theory (union-theories
                       '((:e s03-service-low-equations) (:e svexlist-compose)
                         (:e svexlist-rewrite-top) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory)))))

(defconst *s03-rx-saved-next-expressions*
  (with-fast-alist (car *s03-machine*)
    (svexlist-rewrite-top
     (svexlist-compose *s03-rx-saved-state-expressions* (car *s03-machine*)))))

(defthmd s03-source-rx-register-values-survive-in-the-next-service-state
  (equal (svexlist-eval *s03-rx-saved-next-expressions* env)
         (svexlist-eval (s03-lookup-equations (s03-output-keys *s03-rx-contact-paths*)
                                             (cadr *s03-machine*)) env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs *s03-rx-saved-next-expressions*)
                            (ys (s03-lookup-equations (s03-output-keys *s03-rx-contact-paths*)
                                                      (cadr *s03-machine*)))))
           :in-theory (union-theories
                       '((:e s03-four-state-list-equal-p) (:e s03-output-keys)
                         (:e s03-lookup-equations))
                       (theory 'minimal-theory)))))

(defconst *s03-rx-reset-post-expressions*
  (svexlist-rewrite-top
   (svexlist-compose (s03-service-high-equations *s03-rx-contact-paths*) '(("rst_n" . 0)))))

(local (defthmd s03-reset-eq-denotes
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose xs '(("rst_n" . 0)))) env)
         (svexlist-eval xs (acons "rst_n" 0 env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthm s03-eval-constant-rx-reset-vector
  (equal (svexlist-eval '(0 0 0 0 1 1 0 0) env) '(0 0 0 0 1 1 0 0))
  :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-kind svex-quote->val)))))

(defthmd s03-source-rx-resets-to-the-reference-initial-receiver
  (equal (svexlist-eval (s03-service-high-equations *s03-rx-contact-paths*)
                        (acons "rst_n" 0 env))
         '(0 0 0 0 1 1 0 0))
  :hints (("Goal"
           :use ((:instance s03-reset-eq-denotes
                            (xs (s03-service-high-equations *s03-rx-contact-paths*)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs *s03-rx-reset-post-expressions*)
                            (ys '(0 0 0 0 1 1 0 0))))
           :in-theory (union-theories
                       '(s03-eval-constant-rx-reset-vector (:e s03-service-high-equations)
                         (:e svexlist-compose) (:e svexlist-rewrite-top) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory)))))
