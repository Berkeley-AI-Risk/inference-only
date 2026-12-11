(in-package "SV")
(include-book "source-receiver-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-rx-primitive-env (vals pin rst)
  (append (list (cons "clk" 1) (s14-old-pin "clk" 0)
                (cons "rst_n" rst) (s14-old-pin "rst_n" rst) (s14-old-pin "serial_i" pin))
          (s14-field-env *s14-rx-fields* vals)))

(defconst *s03-rx-pin-and-state-expressions*
  (s03-service-low-equations (append '("rst_n" "uart_rx") *s03-rx-contact-paths*)))

(defthm s03-rx-service-composition-is-a-complete-substitution
  (equal *s03-rx-service-equations*
         (svexlist-rewrite-top
          (svexlist-subst *s03-rx-local-equations* *s03-rx-service-substitution*)))
  :rule-classes nil)

(local (defthmd s03-evaluate-complete-substitution
  (implies (equal out (svexlist-rewrite-top (svexlist-subst local-expressions bindings)))
    (equal (svexlist-eval out env)
           (svexlist-eval local-expressions (svex-alist-eval bindings env))))
  :hints (("Goal" :in-theory (union-theories
                            '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                            (theory 'minimal-theory))))))

(local (defthmd s03-local-receiver-is-the-shared-primitive
  (equal (svexlist-eval *s03-rx-local-equations*
                       (svex-env-fix (s03-rx-primitive-env vals pin rst)))
         (s14-rx-next vals pin rst))
  :hints (("Goal" :in-theory (union-theories
                            '(s14-rx-next s03-rx-primitive-env return-last
                              svexlist-eval-of-svex-env-fix-env)
                            (theory 'minimal-theory))))))

(local (defthmd s03-rx-substitution-denotes-the-local-environment
  (let ((data (svexlist-eval *s03-rx-pin-and-state-expressions* env)))
    (equal (svex-alist-eval *s03-rx-service-substitution* env)
           (svex-env-fix (s03-rx-primitive-env (cddr data) (cadr data) (car data)))))
  :hints (("Goal"
           :in-theory (enable s03-rx-primitive-env s14-old-pin s14-field-env
                              svex-alist-eval svex-eval svex-kind svex-var->name svex-quote->val
                              svexlist-eval svex-env-fix)))))

(defthmd s03-rx-source-step-computes-its-local-primitive
  (let ((data (svexlist-eval *s03-rx-pin-and-state-expressions* env)))
    (equal (svexlist-eval *s03-rx-service-equations* env)
           (s14-rx-next (cddr data) (cadr data) (car data))))
  :hints (("Goal"
           :use (s03-rx-service-composition-is-a-complete-substitution
                 s03-rx-substitution-denotes-the-local-environment
                 (:instance s03-evaluate-complete-substitution
                            (out *s03-rx-service-equations*)
                            (local-expressions *s03-rx-local-equations*)
                            (bindings *s03-rx-service-substitution*))
                 (:instance s03-local-receiver-is-the-shared-primitive
                            (vals (cddr (svexlist-eval *s03-rx-pin-and-state-expressions* env)))
                            (pin (cadr (svexlist-eval *s03-rx-pin-and-state-expressions* env)))
                            (rst (car (svexlist-eval *s03-rx-pin-and-state-expressions* env)))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-fit03-source-uart-rx-step-from-measured-pins-and-registers
  (let* ((edge (s03-source-edge env))
         (pre (mv-nth 1 edge))
         (post (mv-nth 2 edge))
         (data (s03-measured-paths (append '("rst_n" "uart_rx") *s03-rx-contact-paths*) pre)))
    (equal (s03-measured-paths *s03-rx-contact-paths* post)
           (s14-rx-next (cddr data) (cadr data) (car data))))
  :hints (("Goal"
           :use (s03-rx-source-step-computes-its-local-primitive
                 stories260k-fit03-source-measured-receiver-registers-obey-the-uart-equations
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes
                            (paths (append '("rst_n" "uart_rx") *s03-rx-contact-paths*)))
                 (:instance s03-high-equations-denote-the-post-edge-source-probes
                            (paths *s03-rx-contact-paths*)))
           :in-theory (union-theories '((:e append) (:e car) (:e cdr)
                                       (:e s03-known-measured-paths-p) (:e s03-service-low-equations))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
