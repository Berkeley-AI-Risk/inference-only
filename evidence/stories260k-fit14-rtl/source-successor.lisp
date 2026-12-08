(in-package "SV")
(include-book "source-projection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-configured-edges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svex/alist-thms" :dir :system)

; The clock and fixed inputs have priority over the carried state, just as on
; the second call to s260-service-half-clock. Each equation in NEXT is
; evaluated once in the low-phase driving environment.
(defund s260-rise-bindings (next)
  (let ((keys (s260-path-keys *s260-fixed-input-paths*)))
    (list* '("clk" . 1) '("rst_n" . "rst_n") '("uart_rx" . "uart_rx")
           (append (pairlis$ keys (svarlist->svexes keys)) next))))
(defund s260-raised-expressions (xs next)
  (let ((bindings (s260-rise-bindings next))
        (above (s260-specialize-expressions xs '(("clk" . 1)))))
    (with-fast-alist bindings (svexlist-rewrite-top (svexlist-subst-memo above bindings)))))

(defthmd s260-static-values-from-driving
  (implies (and (svarlist-p keys) (subsetp-equal keys (s260-path-keys *s260-fixed-input-paths*)))
    (equal (svex-env-extract keys (s260-driving-env prior level rst rx fixed))
           (svex-env-extract keys fixed)))
  :hints (("Goal" :induct (len keys)
           :in-theory (e/d (svex-env-extract s260-configured-input-visible svarlist-p
                                            svex-env-fastlookup)
                           (s260-driving-env s260-path-keys)))
          (and stable-under-simplificationp
               '(:in-theory (enable svex-env-extract s260-configured-input-visible
                              svex-env-fastlookup svarlist-p)))))
(defthmd s260-identity-config-denotes
  (let ((keys (s260-path-keys *s260-fixed-input-paths*)))
    (equal (svex-alist-eval (pairlis$ keys (svarlist->svexes keys))
                            (s260-driving-env prior level rst rx fixed))
           (svex-env-extract keys fixed)))
  :hints (("Goal" :use ((:instance s260-static-values-from-driving
                          (keys (s260-path-keys *s260-fixed-input-paths*))))
           :in-theory (union-theories '(svex-alist-eval-of-pairlis$-vars
                              (:e s260-path-keys) (:e svarlist-p) (:e subsetp-equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-eval-phase-prefix
  (equal (svex-alist-eval
          (list* '("clk" . 1) '("rst_n" . "rst_n") '("uart_rx" . "uart_rx") rest) env)
         (list* '("clk" . 1) (cons "rst_n" (svex-env-lookup "rst_n" env))
                (cons "uart_rx" (svex-env-lookup "uart_rx" env)) (svex-alist-eval rest env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-eval svex-kind svex-var->name
                                     svex-quote->val))))
(defthmd s260-value-of-input-pins
  (let ((lo (s260-driving-env prior 0 rst rx fixed)))
    (and (equal (svex-env-lookup "rst_n" lo) (4vec-fix rst))
         (equal (svex-env-lookup "uart_rx" lo) (4vec-fix rx))))
  :hints (("Goal" :in-theory (enable s260-driving-env svex-env-lookup))))
(defthmd s260-evaluated-rise-bindings
  (implies (and (4vec-p rst) (4vec-p rx))
    (let ((lo (s260-driving-env prior 0 rst rx fixed)))
      (equal (svex-alist-eval (s260-rise-bindings next) lo)
             (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed))))
  :hints (("Goal" :use (s260-value-of-input-pins
                        (:instance s260-identity-config-denotes (level 0)))
           :expand ((:free (state) (s260-driving-env state 1 rst rx fixed)))
           :in-theory (union-theories '(s260-rise-bindings s260-eval-phase-prefix
                       svex-alist-eval-of-append 4vec-fix-of-4vec)
                       (theory 'minimal-theory)))))
(defthmd s260-driving-high-clock
  (s260-binding-agrees-p '(("clk" . 1)) (s260-driving-env prior 1 rst rx fixed))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p s260-driving-env svex-env-lookup))))
(defthmd s260-raised-expressions-denote
  (implies (and (4vec-p rst) (4vec-p rx))
    (let* ((lo (s260-driving-env prior 0 rst rx fixed))
           (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed)))
      (equal (svexlist-eval (s260-raised-expressions xs next) lo)
             (svexlist-eval xs hi))))
  :hints (("Goal" :in-theory (union-theories '(s260-raised-expressions return-last
              svexlist-rewrite-top-correct s260-substitution-preserves-shared-terms svexlist-eval-of-svexlist-subst s260-evaluated-rise-bindings
              s260-specialized-expressions-denote s260-driving-high-clock) (theory 'minimal-theory)))))

(defund s260-projected-successor-okp (outputs inputs locals exprs table next)
  (let* ((observed (s260-raised-expressions (s260-port-rhses outputs table) next))
         (bindings (pairlis$ locals (s260-port-rhses inputs table)))
         (expected (with-fast-alist bindings
                     (svexlist-rewrite-top (svexlist-subst-memo exprs bindings))))
         (pins '(("clk" . 0))))
    (and (svarlist-p locals) (equal (len locals) (len inputs))
         (subsetp-equal (svexlist-vars exprs) locals)
         (s260-projected-paths-known-p outputs table)
         (s260-projected-paths-known-p inputs table)
         (s260-four-state-list-equal-p (s260-specialize-expressions observed pins)
                                       (s260-specialize-expressions expected pins)))))
(defthmd s260-projected-successor-denotes
  (implies (and (s260-projected-successor-okp outputs inputs locals exprs table next)
                (4vec-p rst) (4vec-p rx))
    (let* ((lo (s260-driving-env prior 0 rst rx fixed))
           (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed))
           (pre (svex-alist-eval table lo))
           (post (svex-alist-eval table hi)))
      (equal (s260-port-values outputs post)
             (svexlist-eval exprs (pairlis$ locals (s260-port-values inputs pre))))))
  :hints (("Goal"
    :use (s260-driving-low-clock
          (:instance s260-four-state-list-equal-denotes
           (env (s260-driving-env prior 0 rst rx fixed))
           (xs (s260-specialize-expressions
                  (s260-raised-expressions (s260-port-rhses outputs table) next) '(("clk" . 0))))
           (ys (s260-specialize-expressions
                 (svexlist-rewrite-top (svexlist-subst exprs (pairlis$ locals (s260-port-rhses inputs table))))
                 '(("clk" . 0))))))
    :in-theory (union-theories '(s260-projected-successor-okp return-last
             s260-specialized-expressions-denote svexlist-rewrite-top-correct s260-raised-expressions-denote
             s260-substitution-preserves-shared-terms svexlist-eval-of-svexlist-subst s260-projected-expressions-denote
             s260-local-environment-values s260-projected-arity)
             (theory 'minimal-theory)))))

(defthmd s260-clocked-register-ports
  (implies (and (s260-projected-successor-okp outputs inputs locals exprs
                              (cadr (s260-machine)) (car (s260-machine)))
                (4vec-p (car pins)) (4vec-p (cadr pins)))
    (let ((edge (s260-service-rise prior pins fixed)))
      (equal (s260-port-values outputs (mv-nth 2 edge))
             (svexlist-eval exprs
               (pairlis$ locals (s260-port-values inputs (mv-nth 1 edge)))))))
  :hints (("Goal" :use ((:instance s260-projected-successor-denotes (table (cadr (s260-machine)))
                     (next (car (s260-machine)))
                     (rst (car pins)) (rx (cadr pins)))
                        (:instance s260-driving-low-clock (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-service-rise s260-half-from-driving-env
                           mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-clocked-combinational-ports
  (implies (and (s260-projected-circuit-okp outputs inputs locals exprs
                              (cadr (s260-machine)) '(("clk" . 0)))
                (4vec-p (car pins)) (4vec-p (cadr pins)))
    (let ((edge (s260-service-rise prior pins fixed)))
      (equal (s260-port-values outputs (mv-nth 1 edge))
             (svexlist-eval exprs
               (pairlis$ locals (s260-port-values inputs (mv-nth 1 edge)))))))
  :hints (("Goal" :use ((:instance s260-projected-circuit-denotes (table (cadr (s260-machine)))
                     (pins '(("clk" . 0))) (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed))
                     )
                        (:instance s260-driving-low-clock (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-service-rise s260-half-from-driving-env
                           mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
