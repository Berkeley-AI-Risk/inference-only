(in-package "SV")
(include-book "source-machine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)


(defconst *s260-reset-low-pins* '(("clk" . 0) ("rst_n" . 0)))
(defconst *s260-clock-past* (make-svar :name "clk" :delay 1))
(defconst *s260-reset-high-context* (list (cons "clk" 1) (cons "rst_n" 0) (cons *s260-clock-past* 0)))
(defconst *s260-enable-keys* (s260-path-keys *s260-work-enable-paths*))
(defun s260-simplified-equations (equations bindings)
 (with-fast-alist bindings (svex-alist-rewrite-top (svex-alist-compose equations bindings))))

(defun s260-binding-agrees-p (bindings env)
  (if (atom bindings) (not bindings)
    (and (consp (car bindings)) (svar-p (caar bindings)) (integerp (cdar bindings))
         (equal (svex-env-lookup (caar bindings) env) (cdar bindings))
         (s260-binding-agrees-p (cdr bindings) env))))

(defthmd s260-agreeing-bindings-lookup
  (implies (s260-binding-agrees-p binds env)
           (equal (svex-env-lookup k (append binds env)) (svex-env-lookup k env)))
  :hints (("Goal" :induct (s260-binding-agrees-p binds env)
           :in-theory (enable s260-binding-agrees-p svex-env-lookup))))

(defthmd s260-agreeing-bindings-equivalent
  (implies (s260-binding-agrees-p binds env)
           (svex-envs-similar (append binds env) env))
  :hints (("Goal" :in-theory (enable svex-envs-similar s260-agreeing-bindings-lookup))))

(defthmd s260-known-bindings-evaluate
  (implies (s260-binding-agrees-p binds env)
           (equal (svex-alist-eval binds env) binds))
  :hints (("Goal" :induct (s260-binding-agrees-p binds env)
           :in-theory (enable svex-alist-eval svex-eval svex-kind svex-quote->val 4vec-fix))))

(defthmd s260-specialize-agreeing-bindings
  (implies (s260-binding-agrees-p bindings env)
    (equal (svex-alist-eval (s260-simplified-equations equations bindings) env)
           (svex-alist-eval equations env)))
  :hints (("Goal" :in-theory (enable s260-simplified-equations
                   s260-known-bindings-evaluate s260-agreeing-bindings-equivalent))))

(defthmd s260-specialize-one-output
  (implies (s260-binding-agrees-p bindings env)
    (equal (svex-eval (svex-rewrite-top (svex-compose expr bindings)) env)
           (svex-eval expr env)))
  :hints (("Goal" :in-theory (enable s260-known-bindings-evaluate s260-agreeing-bindings-equivalent))))

(defun s260-constant-alist-p (xs)
  (if (atom xs) (not xs)
    (and (consp (car xs)) (svar-p (caar xs)) (integerp (cdar xs))
         (s260-constant-alist-p (cdr xs)))))
(defthmd s260-constant-alist-evaluation
  (implies (s260-constant-alist-p xs)
           (equal (svex-alist-eval xs env) xs))
  :hints (("Goal" :induct (s260-constant-alist-p xs)
           :in-theory (enable svex-alist-eval svex-eval svex-kind svex-quote->val 4vec-fix))))

(defund s260-work-enable-keys () *s260-enable-keys*)
(defund s260-quiet-work () (pairlis$ *s260-enable-keys* (repeat (len *s260-enable-keys*) 0)))

(defund s260-checked-outputs-p (alist keys pins expect)
  (let ((reduced (s260-simplified-equations (svex-alist-extract keys alist) pins)))
    (and (equal reduced expect) (s260-constant-alist-p expect))))
(defthmd s260-checked-outputs-denote
  (implies (and (s260-checked-outputs-p alist keys bindings expected)
                (s260-binding-agrees-p bindings env))
           (equal (svex-env-extract keys (svex-alist-eval alist env)) expected))
  :hints (("Goal" :use ((:instance s260-specialize-agreeing-bindings
                         (equations (svex-alist-extract keys alist))))
           :in-theory (union-theories '(s260-checked-outputs-p
                         s260-constant-alist-evaluation svex-alist-eval-of-svex-alist-extract)
                         (theory 'minimal-theory)))))

(defthmd s260-verified-reset-work-projection
  (s260-checked-outputs-p (cadr (s260-machine)) (s260-work-enable-keys)
                           *s260-reset-low-pins* (s260-quiet-work))
  :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e cdr) (:e s260-work-enable-keys) (:e s260-quiet-work) (:e s260-checked-outputs-p)) (theory 'minimal-theory)))))

(defthmd s260-reset-work-projection
  (implies (s260-binding-agrees-p *s260-reset-low-pins* env)
    (equal (svex-env-extract (s260-work-enable-keys)
                             (svex-alist-eval (cadr (s260-machine)) env))
           (s260-quiet-work)))
  :hints (("Goal" :use (s260-verified-reset-work-projection
                        (:instance s260-checked-outputs-denote
                           (alist (cadr (s260-machine))) (keys (s260-work-enable-keys))
                           (bindings *s260-reset-low-pins*) (expected (s260-quiet-work))))
           :in-theory (theory 'minimal-theory))))

(defund s260-checked-port-p (key equations bindings expected)
  (and (svar-p key)
       (s260-checked-outputs-p equations (list key) bindings (list (cons key expected)))))
(defthmd s260-equal-conses
  (equal (equal (cons a b) (cons c d)) (and (equal a c) (equal b d))))
(defthmd s260-checked-port-denotes
  (implies (and (s260-checked-port-p key equations bindings expected)
                (s260-binding-agrees-p bindings env))
           (equal (svex-env-lookup key (svex-alist-eval equations env)) expected))
  :hints (("Goal" :use ((:instance s260-checked-outputs-denote (alist equations)
                              (keys (list key)) (expected (list (cons key expected)))))
           :expand ((:free (e) (svex-env-extract (list key) e))
                    (:free (e) (svex-env-extract nil e)))
           :in-theory (union-theories '(s260-checked-port-p svar-fix-when-svar-p svex-env-fastlookup
                            car-cons cdr-cons s260-equal-conses atom (:e consp))
                            (theory 'minimal-theory)))))

(defthmd s260-verified-low-clock
  (s260-checked-port-p *s260-clock-past* (car (s260-machine)) *s260-reset-low-pins* 0)
  :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e cdr) (:e s260-checked-port-p)) (theory 'minimal-theory)))))
(defthmd s260-verified-high-tx
  (s260-checked-port-p "uart_tx" (cadr (s260-machine)) *s260-reset-high-context* 1)
  :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e cdr) (:e s260-checked-port-p)) (theory 'minimal-theory)))))

(defund s260-driving-env (prior clk rst rx fixed)
  (list* (cons "clk" clk) (cons "rst_n" rst) (cons "uart_rx" rx)
         (append (svex-env-extract (s260-path-keys *s260-fixed-input-paths*) fixed) prior)))
(defthmd s260-half-from-driving-env
  (equal (s260-service-half-clock prior clk rst rx fixed)
         (let ((env (s260-driving-env prior clk rst rx fixed)))
           (mv (svex-alist-eval (car (s260-machine)) env)
               (svex-alist-eval (cadr (s260-machine)) env))))
  :hints (("Goal" :in-theory (union-theories '(s260-service-half-clock s260-driving-env)
                                              (theory 'minimal-theory)))))
(defthmd s260-low-driving-agrees
  (s260-binding-agrees-p *s260-reset-low-pins* (s260-driving-env prior 0 0 rx fixed))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p s260-driving-env svex-env-lookup))))

(defthmd s260-absent-extracted-key
  (implies (not (member-equal key (svarlist-fix keys)))
           (not (hons-assoc-equal key (svex-env-extract keys env))))
  :hints (("Goal" :induct (len keys)
           :in-theory (enable svarlist-fix svex-env-extract))))
(defthmd s260-lookup-high-driving-past
  (equal (svex-env-lookup *s260-clock-past* (s260-driving-env prior 1 0 rx fixed))
         (svex-env-lookup *s260-clock-past* prior))
  :hints (("Goal" :in-theory (enable s260-driving-env svex-env-lookup svex-env-boundp s260-absent-extracted-key))))

(defthmd s260-high-driving-agrees
  (implies (equal (svex-env-lookup *s260-clock-past* prior) 0)
           (s260-binding-agrees-p *s260-reset-high-context* (s260-driving-env prior 1 0 rx fixed)))
  :hints (("Goal" :use s260-lookup-high-driving-past
           :in-theory (enable s260-binding-agrees-p s260-driving-env svex-env-lookup))))

(defthmd s260-low-reset-clock
  (equal (svex-env-lookup *s260-clock-past* (mv-nth 0 (s260-service-half-clock prior 0 0 rx fixed))) 0)
  :hints (("Goal" :use (s260-verified-low-clock s260-low-driving-agrees
                        (:instance s260-checked-port-denotes (key *s260-clock-past*) (expected 0)
                         (equations (car (s260-machine))) (bindings *s260-reset-low-pins*)
                         (env (s260-driving-env prior 0 0 rx fixed))))
           :in-theory (union-theories '(s260-half-from-driving-env mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
(defthmd s260-low-reset-controls
  (equal (svex-env-extract (s260-work-enable-keys)
                           (mv-nth 1 (s260-service-half-clock prior 0 0 rx fixed)))
         (s260-quiet-work))
  :hints (("Goal" :use (s260-low-driving-agrees
                       (:instance s260-reset-work-projection (env (s260-driving-env prior 0 0 rx fixed))))
           :in-theory (union-theories '(s260-half-from-driving-env mv-nth (:e zp) (:e mv-nth) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
(defthmd s260-high-reset-tx
  (implies (equal (svex-env-lookup *s260-clock-past* prior) 0)
           (equal (svex-env-lookup "uart_tx" (mv-nth 1 (s260-service-half-clock prior 1 0 rx fixed))) 1))
  :hints (("Goal" :use (s260-verified-high-tx s260-high-driving-agrees
                        (:instance s260-checked-port-denotes (key "uart_tx") (expected 1)
                          (equations (cadr (s260-machine))) (bindings *s260-reset-high-context*)
                          (env (s260-driving-env prior 1 0 rx fixed))))
           :in-theory (union-theories '(s260-half-from-driving-env mv-nth (:e zp) (:e mv-nth) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-half-shape
  (and (consp (s260-service-half-clock prior clk rst rx fixed))
       (consp (cdr (s260-service-half-clock prior clk rst rx fixed))))
  :hints (("Goal" :in-theory (union-theories '(s260-half-from-driving-env cdr-cons)
                                             (theory 'minimal-theory)))))
(defthm stories260k-rtl-complete-service-reset-edge-is-quiet-and-drives-idle-tx
  (let ((edge (s260-service-rise prior (list 0 rx) fixed)))
    (and (equal (svex-env-extract (s260-work-enable-keys) (mv-nth 1 edge))
                (s260-quiet-work))
         (equal (svex-env-lookup "uart_tx" (mv-nth 2 edge)) 1)))
  :hints (("Goal" :use (s260-low-reset-controls s260-low-reset-clock
                        (:instance s260-high-reset-tx
                          (prior (mv-nth 0 (s260-service-half-clock prior 0 0 rx fixed)))))
           :in-theory (union-theories '(s260-service-rise s260-half-shape mv-nth
                          (:e zp) (:e mv-nth) car-cons cdr-cons)
                          (theory 'minimal-theory))))
  :rule-classes nil)

(defund s260-reset-snapshot-p (row)
  (and (equal (svex-env-extract (s260-work-enable-keys) (car row)) (s260-quiet-work))
       (equal (svex-env-lookup "uart_tx" (cadr row)) 1)))

(defthmd s260-any-reset-sample
  (implies (equal (car pins) 0)
    (b* (((mv & pre post) (s260-service-rise prior pins fixed)))
      (s260-reset-snapshot-p (list pre post))))
  :hints (("Goal" :use ((:instance stories260k-rtl-complete-service-reset-edge-is-quiet-and-drives-idle-tx
                                   (rx (cadr pins))))
           :in-theory (union-theories '(s260-reset-snapshot-p s260-service-rise s260-half-shape
                                        car-cons cdr-cons mv-nth (:e zp) (:e mv-nth))
                                      (theory 'minimal-theory)))))

(defun s260-every-reset-sample-p (pins trace)
  (if (endp pins) (endp trace)
    (and (consp trace)
         (or (not (equal (caar pins) 0)) (s260-reset-snapshot-p (car trace)))
         (s260-every-reset-sample-p (cdr pins) (cdr trace)))))

(defthm stories260k-rtl-every-reset-edge-drives-idle-tx-and-suppresses-work
  (s260-every-reset-sample-p pins (s260-source-trace pins prior fixed))
  :hints (("Goal" :induct (s260-source-trace pins prior fixed)
           :in-theory (union-theories '(s260-source-trace s260-every-reset-sample-p endp
                                      car-cons cdr-cons s260-any-reset-sample)
                                      (theory 'minimal-theory)))))
