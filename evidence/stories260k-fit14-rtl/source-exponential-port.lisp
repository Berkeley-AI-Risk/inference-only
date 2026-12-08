(in-package "SV")

(include-book "source-trained-weight-port" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s260-exp-names* '("request_valid_i" "index_i" "rst_n" "clear_i" "value_mem" "endpoint_value"
         "endpoint_select_q" "response_valid_q" "response_index_fault_q" "range_fault_o" "low_data_q"))
(defconst *s260-exp-results* '("low_data_q" "endpoint_select_q" "response_valid_o" "value_o" "response_fault_o" "range_fault_o"))
(defun s260-exp-settle (fields env)
  (if (endp fields) env
    (b* (((list name width) (car fields))
         (mod (cadr *s260-memory-modules*))
         (rhs (with-fast-alist env (svex-rewrite-top (svex-compose (s14-module-driver name width mod) env)))))
     (s260-exp-settle (cdr fields) (acons name rhs env)))))
(defund s260-exp-edge-forms ()
  (b* ((old (s260-exp-settle '(("rom_data_q" 32) ("invalid_encoding" 1) ("invalid_index" 1))
              (acons "clk" 0 (pairlis$ *s260-exp-names* *s260-exp-names*))))
       (rise (acons "clk" 1 (acons "rst_n" "rst_n" (s14-delay old))))
       (next (s260-exp-settle '(("endpoint_select_q" 1) ("low_data_q" 32) ("response_valid_q" 1)
                 ("response_index_fault_q" 1) ("range_fault_o" 1)) rise))
       (out (s260-exp-settle '(("rom_data_q" 32) ("invalid_encoding" 1) ("value_o" 31)
                 ("response_valid_o" 1) ("response_fault_o" 1)) (acons "endpoint_value" "endpoint_value" next))))
    (s260-port-rhses *s260-exp-results* out)))
(defund s260-exp-paths (names) (s260-child-paths '("core" "exponential") names))

; Symbolic comparison of small cones; descend past wide configurable arrays.
(defun s260-small-rom-cone-p (a b)
  (not (intersectp-equal (s260-path-keys *s260-rom-config-names*) (svexlist-vars (list a b)))))
(defun s260-rom-equivalent-p (depth listp a b)
 (cond ((hons-equal a b) t)
       ((zp depth) nil)
       (listp (and (consp a) (consp b) (s260-rom-equivalent-p (1- depth) nil (car a) (car b))
                    (s260-rom-equivalent-p (1- depth) t (cdr a) (cdr b))))
       (t (or (and (eq (svex-kind a) :call) (eq (svex-kind b) :call) (eq (svex-call->fn a) (svex-call->fn b))
                   (s260-rom-equivalent-p (1- depth) t (svex-call->args a) (svex-call->args b)))
              (and (s260-small-rom-cone-p a b) (s260-four-state-equal-p a b))))))
(defthmd s260-rom-equivalent-denotes
  (implies (s260-rom-equivalent-p depth listp a b)
    (if listp (equal (svexlist-eval a env) (svexlist-eval b env))
      (equal (svex-eval a env) (svex-eval b env))))
  :hints (("Goal" :induct (s260-rom-equivalent-p depth listp a b)
           :in-theory (union-theories '(s260-rom-equivalent-p hons-equal s260-four-state-equal-denotes
                svex-eval-when-fncall (:induction s260-rom-equivalent-p)) (theory 'minimal-theory))
           :expand ((:free (x) (svexlist-eval (cons (car a) x) env))
                    (svexlist-eval a env) (svexlist-eval b env)))))

(local (acl2::set-slow-alist-action nil))
(defun s260-exp-replace-word (x node)
  (declare (xargs :guard t))
  (cond ((hons-equal x node) "trained-read-word") ((atom x) x)
        (t (hons (s260-exp-replace-word (car x) node) (s260-exp-replace-word (cdr x) node)))))
(local (memoize 's260-exp-replace-word ))
(defun s260-exp-read-node (nodes)
  (cond ((endp nodes) nil)
        ((and (eq (caar nodes) 'partsel) (eql (caddar nodes) 32)
              (equal (car (cadddr (car nodes))) 'concat) (equal (cadr (cadddr (car nodes))) 131072)) (car nodes))
        (t (s260-exp-read-node (cdr nodes)))))
(defund s260-exp-read-in (xs)
  (b* (((mv nodes table) (svexlist-toposort xs nil nil))
       (- (fast-alist-free table)))
    (s260-exp-read-node nodes)))
(defund s260-exp-factor (xs node)
  (s260-exp-replace-word xs node))

(defthmd s260-single-cut-eval
  (equal (svexlist-eval (svexlist-compose xs (list (cons "trained-read-word" cut))) env)
         (svexlist-eval xs (acons "trained-read-word" (svex-eval cut env) env)))
  :hints (("Goal" :in-theory (enable svexlist-eval-of-svexlist-compose svex-alist-eval))))
(defund s260-exp-equivalent-p (x y)
  (b* ((a (s260-exp-read-in x)) (b (s260-exp-read-in y)) (u (s260-exp-factor x a)) (v (s260-exp-factor y b)))
    (and (consp a) (consp b) (s260-rom-equivalent-p 64 nil a b)
         (hons-equal x (svexlist-compose u (list (cons "trained-read-word" a))))
         (hons-equal y (svexlist-compose v (list (cons "trained-read-word" b))))
         (s260-four-state-list-equal-p u v))))
(defthmd s260-exp-equivalent-denotes
  (implies (s260-exp-equivalent-p x y) (equal (svexlist-eval x env) (svexlist-eval y env)))
  :hints (("Goal" :use ((:instance s260-rom-equivalent-denotes (depth 64) (listp nil)
                          (a (s260-exp-read-in x)) (b (s260-exp-read-in y)))
                (:instance s260-single-cut-eval (xs (s260-exp-factor x (s260-exp-read-in x))) (cut (s260-exp-read-in x)))
                (:instance s260-single-cut-eval (xs (s260-exp-factor y (s260-exp-read-in y))) (cut (s260-exp-read-in y)))
                (:instance s260-four-state-list-equal-denotes (xs (s260-exp-factor x (s260-exp-read-in x)))
                   (ys (s260-exp-factor y (s260-exp-read-in y))) (env (acons "trained-read-word" (svex-eval (s260-exp-read-in y) env) env))))
           :in-theory (union-theories '(s260-exp-equivalent-p hons-equal) (theory 'minimal-theory)))))

(defund s260-exp-port-step-okp (outputs inputs locals exprs table next bindings)
  (let* ((observed (s260-raised-expressions (s260-port-rhses outputs table) next))
         (subst (pairlis$ locals (s260-port-rhses inputs table)))
         (expected (with-fast-alist subst (svexlist-rewrite-top (svexlist-subst-memo exprs subst)))))
    (and (svarlist-p locals) (equal (len locals) (len inputs)) (subsetp-equal (svexlist-vars exprs) locals)
         (s260-projected-paths-known-p outputs table) (s260-projected-paths-known-p inputs table)
         (s260-exp-equivalent-p (s260-specialize-expressions observed bindings) (s260-specialize-expressions expected bindings)))))
(defthmd s260-exp-port-step-denotes
  (implies (and (s260-exp-port-step-okp outputs inputs locals exprs table next bindings)
                (s260-binding-agrees-p bindings (s260-driving-env prior 0 rst rx fixed)) (4vec-p rst) (4vec-p rx))
    (let* ((lo (s260-driving-env prior 0 rst rx fixed)) (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed))
           (pre (svex-alist-eval table lo)) (post (svex-alist-eval table hi)))
      (equal (s260-port-values outputs post) (svexlist-eval exprs (pairlis$ locals (s260-port-values inputs pre))))))
  :hints (("Goal"
    :use (
          (:instance s260-exp-equivalent-denotes
           (env (s260-driving-env prior 0 rst rx fixed))
           (x (s260-specialize-expressions
                  (s260-raised-expressions (s260-port-rhses outputs table) next) bindings))
           (y (s260-specialize-expressions
                 (svexlist-rewrite-top (svexlist-subst exprs (pairlis$ locals (s260-port-rhses inputs table))))
                 bindings))))
    :in-theory (union-theories '(s260-exp-port-step-okp hons-equal return-last
             s260-specialized-expressions-denote svexlist-rewrite-top-correct s260-raised-expressions-denote
             s260-substitution-preserves-shared-terms svexlist-eval-of-svexlist-subst s260-projected-expressions-denote
             s260-local-environment-values s260-projected-arity)
             (theory 'minimal-theory)))))

(defthmd s260-checked-source-exp-port-step
  (s260-exp-port-step-okp (s260-exp-paths *s260-exp-results*) (s260-exp-paths *s260-exp-names*) *s260-exp-names*
      (s260-exp-edge-forms) (s260-rom-probe-table) (car (s260-machine)) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-exp-port-step-okp) (:e s260-exp-paths)
               (:e s260-exp-edge-forms) (:e s260-rom-probe-table) (:e s260-machine) (:e car)) (theory 'minimal-theory)))))

(defun s260-rom-contact-list-p (paths)
  (if (endp paths) t
    (let* ((name (car paths)) (key (make-svar :name name)))
      (and (if (member-equal name *s260-rom-config-names*)
               (equal (svex-lookup key (s260-rom-probe-table)) (svex-var key))
             (svex-lookup key (s260-instrumented-ports)))
           (s260-rom-contact-list-p (cdr paths))))))
(defun s260-rom-values (paths snapshot fixed)
  (if (endp paths) nil
    (let ((name (car paths)))
      (cons (s260-pin name (if (member-equal name *s260-rom-config-names*) fixed snapshot))
            (s260-rom-values (cdr paths) snapshot fixed)))))
(defthmd s260-promoted-rom-inputs
  (implies (s260-rom-contact-list-p paths)
    (let ((env (s260-driving-env prior level rst rx fixed)))
      (equal (s260-port-values paths (svex-alist-eval (s260-rom-probe-table) env))
             (s260-rom-values paths (svex-alist-eval (s260-instrumented-ports) env) fixed))))
  :hints (("Goal" :induct (len paths)
           :in-theory (union-theories '(s260-rom-contact-list-p s260-rom-values s260-port-values s260-rom-port
                  s260-full-port s260-pin (:induction len) s260-rom-table-keeps-service-contacts s260-static-rom-probe)
                    (theory 'minimal-theory)))
          ("Subgoal *1/1" :use ((:instance s260-fixed-rom-port-agrees (name (car paths)))
                                (:instance s260-rom-port-is-measured (name (car paths)) (env (s260-driving-env prior level rst rx fixed))))
           :in-theory (union-theories '(s260-rom-contact-list-p s260-rom-values s260-port-values s260-rom-port s260-full-port s260-pin)
                       (theory 'minimal-theory)))))
(defthmd s260-rom-table-shares-outputs
  (implies (s260-projected-paths-known-p paths (s260-instrumented-ports))
    (equal (s260-port-values paths (svex-alist-eval (s260-rom-probe-table) env))
           (s260-port-values paths (svex-alist-eval (s260-instrumented-ports) env))))
  :hints (("Goal" :induct (len paths) :in-theory (union-theories '(s260-projected-paths-known-p s260-port-values
                    s260-rom-table-keeps-service-contacts (:induction len)) (theory 'minimal-theory)))))
(defthmd s260-exp-contact-names-checked
  (and (s260-rom-contact-list-p (s260-exp-paths *s260-exp-names*))
       (s260-projected-paths-known-p (s260-exp-paths *s260-exp-results*) (s260-instrumented-ports)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-rom-contact-list-p) (:e s260-exp-paths)
                      (:e s260-projected-paths-known-p) (:e s260-instrumented-ports)) (theory 'minimal-theory)))))
(defthmd s260-source-exp-edge
  (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
      (equal (s260-port-values (s260-exp-paths *s260-exp-results*) post)
             (svexlist-eval (s260-exp-edge-forms)
                (pairlis$ *s260-exp-names* (s260-rom-values (s260-exp-paths *s260-exp-names*) pre fixed))))))
  :hints (("Goal" :use (s260-checked-source-exp-port-step s260-exp-contact-names-checked
             (:instance s260-driving-low-clock (rst (car pins)) (rx (cadr pins)))
             (:instance s260-exp-port-step-denotes (outputs (s260-exp-paths *s260-exp-results*)) (inputs (s260-exp-paths *s260-exp-names*))
                (locals *s260-exp-names*) (exprs (s260-exp-edge-forms)) (table (s260-rom-probe-table)) (next (car (s260-machine)))
                (bindings '(("clk" . 0))) (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-instrumented-rise s260-promoted-rom-inputs s260-rom-table-shares-outputs
                      mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
