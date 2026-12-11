(in-package "SV")
(include-book "source-head-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-service-head-decode-inputs* (svexlist-vars (car *s03-head-schedule-equations*)))
(defconst *s03-service-head-decode-input-paths* (s03-head-cursor-input-paths *s03-service-head-decode-inputs*))
(defconst *s03-service-head-decode-output-paths* (s260-child-paths '("core") *s03-head-decode-keys*))

(defconst *s03-service-head-decode-bindings*
  (pairlis$ *s03-service-head-decode-inputs* (s03-work-low-equations *s03-service-head-decode-input-paths*)))
(defconst *s03-service-head-decode-composed*
  (with-fast-alist *s03-service-head-decode-bindings*
    (svexlist-rewrite-top (svexlist-subst (car *s03-head-schedule-equations*) *s03-service-head-decode-bindings*))))

(local (defthmd s03-head-decode-probes-follow-the-extracted-decoder
  (equal (svexlist-eval (s03-work-low-equations *s03-service-head-decode-output-paths*) env)
         (svexlist-eval *s03-service-head-decode-composed* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-work-low-equations *s03-service-head-decode-output-paths*))
                            (ys *s03-service-head-decode-composed*)))
           :in-theory (union-theories '((:e s03-work-low-equations) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-head-decoder-substitution-denotes
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst local bindings)) env)
         (svexlist-eval local (svex-alist-eval bindings env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-head-decode-composition-denotes-bound-observations
  (equal (svexlist-eval *s03-service-head-decode-composed* env)
         (svexlist-eval (car *s03-head-schedule-equations*) (svex-alist-eval *s03-service-head-decode-bindings* env)))
  :hints (("Goal"
           :use ((:instance s03-head-decoder-substitution-denotes
                            (local (car *s03-head-schedule-equations*)) (bindings *s03-service-head-decode-bindings*)))
           :in-theory (union-theories '((:e svexlist-rewrite-top) (:e svexlist-subst)) (theory 'minimal-theory))))))

(defthmd s03-source-head-measured-decode-uses-the-measured-coordinates
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre)
           (svexlist-eval (car *s03-head-schedule-equations*)
             (pairlis$ *s03-service-head-decode-inputs* (s03-measured-paths *s03-service-head-decode-input-paths* pre)))))
  :hints (("Goal"
           :use (s03-head-decode-probes-follow-the-extracted-decoder s03-head-decode-composition-denotes-bound-observations
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-service-head-decode-input-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-service-head-decode-output-paths*))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-service-head-decode-inputs*)
                            (vals (s03-work-low-equations *s03-service-head-decode-input-paths*))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                       (:e pairlis$) (:e len) (:e svarlist-p) (:e car))
                                      (theory 'minimal-theory)))))

(defund s03-specialize-head-decoder (pc)
  (let ((binding (list (cons "pc" pc))))
    (with-fast-alist binding
      (svexlist-rewrite-top (svexlist-compose (car *s03-head-schedule-equations*) binding)))))

(local (defthm s03-physical-head-decode-literal-cases
  (and (equal (svexlist-eval (s03-specialize-head-decoder 98) env) '(0 98 1 512 1 1 0))
       (equal (svexlist-eval (s03-specialize-head-decoder 99) env) '(6 99 1 512 64 1 1)))
  :hints (("Goal" :in-theory (union-theories '((:e s03-specialize-head-decoder) svexlist-eval-of-cons
                                              svexlist-eval-nil svex-eval-of-quoted (:e svex-kind)
                                              (:e svex-quote->val))
                                            (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-bound-head-pc-repeats-the-known-coordinate
  (implies (and (integerp pc) (equal (svex-env-lookup "pc" env) pc))
    (svex-envs-agree *s03-service-head-decode-inputs* (append (svex-alist-eval (list (cons "pc" pc)) env) env) env))
  :hints (("Goal"
           :in-theory (enable svex-alist-eval svex-alist-eval-aux svex-envs-agree svex-env-lookup svex-env-fix
                              svex-eval svex-kind svex-quote->val 4vec-p-when-integerp)))))

(local (defthmd s03-specialized-head-decode-denotes-the-actual-decode
  (implies (and (integerp pc) (equal (svex-env-lookup "pc" env) pc))
    (equal (svexlist-eval (s03-specialize-head-decoder pc) env)
           (svexlist-eval (car *s03-head-schedule-equations*) env)))
  :hints (("Goal"
           :use (s03-bound-head-pc-repeats-the-known-coordinate
                 (:instance svexlist-eval-when-envs-agree
                            (x (car *s03-head-schedule-equations*))
                            (env1 (append (svex-alist-eval (list (cons "pc" pc)) env) env)) (env2 env)))
           :in-theory (union-theories '(s03-specialize-head-decoder svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-compose return-last (:e car) (:e svexlist-vars))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-source-head-decode-contacts-give-the-clear-and-tied-mac-dimensions
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (inputs (s03-measured-paths *s03-service-head-decode-input-paths* pre))
         (pc (svex-env-lookup "pc" (pairlis$ *s03-service-head-decode-inputs* inputs))))
    (implies (or (equal pc 98) (equal pc 99))
      (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre)
             (if (equal pc 98) '(0 98 1 512 1 1 0) '(6 99 1 512 64 1 1)))))
  :hints (("Goal"
           :use (s03-source-head-measured-decode-uses-the-measured-coordinates
                 (:instance s03-physical-head-decode-literal-cases
                            (env (pairlis$ *s03-service-head-decode-inputs*
                                           (s03-measured-paths *s03-service-head-decode-input-paths*
                                                               (mv-nth 1 (s03-work-edge env))))))
                 (:instance s03-specialized-head-decode-denotes-the-actual-decode
                            (pc (svex-env-lookup "pc"
                                  (pairlis$ *s03-service-head-decode-inputs*
                                            (s03-measured-paths *s03-service-head-decode-input-paths*
                                                                (mv-nth 1 (s03-work-edge env))))))
                            (env (pairlis$ *s03-service-head-decode-inputs*
                                           (s03-measured-paths *s03-service-head-decode-input-paths*
                                                               (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '((:e integerp)) (theory 'minimal-theory))))
  :rule-classes nil)
