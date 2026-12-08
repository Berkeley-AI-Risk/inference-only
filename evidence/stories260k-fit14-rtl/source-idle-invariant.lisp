(in-package "SV")

(include-book "source-observer-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-configured-edges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s260-idle-control-path-p (name)
  (or (stringp name)
      (and (consp name)
           (or (member-equal (car name) '("rx" "tx"))
               (and (equal (car name) "core")
                    (or (member-equal (cdr name) '("age" "pc" "fault" "ii" "jj" "kk" "ell" "pos" "last_q" "busy" "start" "cancel" "rst_n" "done"
                                             "issue" "store" "live" "slow" "bad_result" "bad_issue"))
                        (and (consp (cdr name)) (member-equal (cadr name) '("divider" "root"))
                             (member-equal (cddr name) '("busy_q" "response_valid_o" "response_fault_o" "request_valid_i" "response_ready_i" "rst_n" "cancel_i")))))))))
(defun s260-idle-keys (keys)
  (if (endp keys) nil
    (let ((key (car keys))) (if (s260-idle-control-path-p (svar->name key)) (cons key (s260-idle-keys (cdr keys))) (s260-idle-keys (cdr keys))))))
(defund s260-idle-candidates () (s260-idle-keys (svex-alist-keys (car (s260-machine)))))
(defund s260-next-input-formulas (keys)
  (s260-raised-expressions (svex-alist-vals (svex-alist-extract keys (car (s260-machine)))) (car (s260-machine))))
(defun s260-pick-constant-bits (keys xs)
  (if (endp keys) nil
    (let ((x (car xs)))
      (if (integerp x) (acons (car keys) x (s260-pick-constant-bits (cdr keys) (cdr xs)))
        (s260-pick-constant-bits (cdr keys) (cdr xs))))))
(defund s260-reset-candidates ()
  (s260-pick-constant-bits (s260-idle-candidates)
    (s260-specialize-expressions (s260-next-input-formulas (s260-idle-candidates)) *s260-reset-low-pins*)))
(defun s260-retain-holding-bindings (bindings exprs)
  (if (endp bindings) nil
    (if (hons-equal (cdar bindings) (car exprs))
        (cons (car bindings) (s260-retain-holding-bindings (cdr bindings) (cdr exprs)))
      (s260-retain-holding-bindings (cdr bindings) (cdr exprs)))))
(defund s260-held-on-idle (candidate)
  (s260-retain-holding-bindings candidate (s260-specialize-expressions (s260-next-input-formulas (strip-cars candidate))
               (append '(("clk" . 0) ("rst_n" . 1) ("uart_rx" . 1)) candidate))))
(defun s260-stable-idle-bindings (candidate fuel)
  (declare (xargs :measure (nfix fuel) :hints (("Goal" :in-theory (disable s260-held-on-idle)))))
  (if (zp fuel) candidate
    (let ((next (s260-held-on-idle candidate)))
      (if (hons-equal next candidate) candidate (s260-stable-idle-bindings next (1- fuel))))))
(defund s260-idle-invariant-bits () (s260-stable-idle-bindings (s260-reset-candidates) 12))

(defund s260-idle-inputs () (append '(("clk" . 0) ("rst_n" . 1) ("uart_rx" . 1)) (s260-idle-invariant-bits)))
(defund s260-idle-post-keys () '("uart_tx" ("core" "root" . "busy_q") ("core" "divider" . "busy_q") "busy"))
(defund s260-idle-controls (paths rise)
  (let ((exprs (s260-port-rhses paths (s260-instrumented-ports))))
    (s260-specialize-expressions (if rise (s260-raised-expressions exprs (car (s260-machine))) exprs) (s260-idle-inputs))))

(local (defthmd s260-idle-single-eval
  (equal (svexlist-eval (list x) env) (list (svex-eval x env)))
  :hints (("Goal" :expand ((svexlist-eval (list x) env))))))
(defund s260-one-next-bit-okp (key value bindings next)
  (let ((rhs (svex-lookup key next)))
    (and (svar-p key) rhs (integerp value)
         (equal (s260-specialize-expressions (s260-raised-expressions (list rhs) next) bindings) (list value)))))
(defun s260-next-bits-okp (bits bindings next)
  (if (atom bits) (not bits)
    (and (consp (car bits)) (s260-one-next-bit-okp (caar bits) (cdar bits) bindings next)
         (s260-next-bits-okp (cdr bits) bindings next))))
(defthmd s260-one-next-bit-follows
  (implies (and (s260-one-next-bit-okp key value bindings next) (4vec-p rst) (4vec-p rx)
                (s260-binding-agrees-p bindings (s260-driving-env prior 0 rst rx fixed)))
    (let* ((lo (s260-driving-env prior 0 rst rx fixed)) (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed)))
      (equal (svex-env-lookup key (svex-alist-eval next hi)) value)))
  :hints (("Goal" :use ((:instance s260-specialized-expressions-denote
                 (xs (s260-raised-expressions (list (svex-lookup key next)) next))
                 (env (s260-driving-env prior 0 rst rx fixed)))
               (:instance s260-raised-expressions-denote (xs (list (svex-lookup key next))))
               (:instance s260-literal-word-evaluates (x value) (env (s260-driving-env prior 0 rst rx fixed))))
           :in-theory (union-theories '(s260-one-next-bit-okp s260-idle-single-eval svex-env-lookup-of-svex-alist-eval
                             car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))
(defthmd s260-next-bits-follow
  (implies (and (s260-next-bits-okp bits bindings next) (4vec-p rst) (4vec-p rx)
                (s260-binding-agrees-p bindings (s260-driving-env prior 0 rst rx fixed)))
    (let* ((lo (s260-driving-env prior 0 rst rx fixed)) (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed)))
       (s260-binding-agrees-p bits (svex-alist-eval next hi))))
  :hints (("Goal" :induct (len bits) :in-theory (union-theories '(len s260-next-bits-okp s260-binding-agrees-p
              s260-one-next-bit-follows endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/1" :use ((:instance s260-one-next-bit-follows (key (caar bits)) (value (cdar bits))))
           :in-theory (union-theories '(s260-next-bits-okp s260-binding-agrees-p s260-one-next-bit-okp endp atom) (theory 'minimal-theory)))))
(defthmd s260-reset-and-idle-successors-checked
  (and (equal (len (s260-idle-invariant-bits)) 58)
       (s260-next-bits-okp (s260-idle-invariant-bits) *s260-reset-low-pins* (car (s260-machine)))
       (s260-next-bits-okp (s260-idle-invariant-bits) (s260-idle-inputs) (car (s260-machine))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-idle-invariant-bits) (:e s260-machine) (:e car) (:e s260-idle-inputs)
                                       (:e s260-next-bits-okp) (:e len)) (theory 'minimal-theory)))))

(defun s260-internal-keys-p (bits)
  (if (endp bits) t
    (and (svar-p (caar bits)) (not (member-equal (caar bits) '("clk" "rst_n" "uart_rx")))
         (not (member-equal (caar bits) (svarlist-fix (s260-path-keys *s260-fixed-input-paths*))))
         (s260-internal-keys-p (cdr bits)))))
(defthmd s260-internal-key-sees-prior
  (implies (and (svar-p key) (not (member-equal key '("clk" "rst_n" "uart_rx")))
                (not (member-equal key (svarlist-fix (s260-path-keys *s260-fixed-input-paths*)))))
    (equal (svex-env-lookup key (s260-driving-env prior level rst rx fixed)) (svex-env-lookup key prior)))
  :hints (("Goal" :in-theory (enable s260-driving-env svex-env-lookup svex-env-boundp s260-absent-extracted-key))))
(defthmd s260-internal-bindings-see-prior
  (implies (s260-internal-keys-p bits)
    (equal (s260-binding-agrees-p bits (s260-driving-env prior level rst rx fixed)) (s260-binding-agrees-p bits prior)))
  :hints (("Goal" :induct (len bits)
           :in-theory (union-theories '(len s260-internal-keys-p s260-binding-agrees-p s260-internal-key-sees-prior endp atom)
                            (theory 'minimal-theory)))))
(defthmd s260-checked-idle-keys
  (s260-internal-keys-p (s260-idle-invariant-bits))
  :hints (("Goal" :in-theory (union-theories '((:e s260-internal-keys-p) (:e s260-idle-invariant-bits)) (theory 'minimal-theory)))))
(defthmd s260-identity-bindings-append
  (implies (true-listp a)
    (equal (s260-binding-agrees-p (append a b) env)
           (and (s260-binding-agrees-p a env) (s260-binding-agrees-p b env))))
  :hints (("Goal" :induct (len a) :in-theory (enable s260-binding-agrees-p))))
(defthmd s260-released-idle-pins-agree
  (s260-binding-agrees-p '(("clk" . 0) ("rst_n" . 1) ("uart_rx" . 1)) (s260-driving-env prior 0 1 1 fixed))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p s260-driving-env svex-env-lookup))))
(defthmd s260-idle-sample-bindings
  (implies (s260-binding-agrees-p (s260-idle-invariant-bits) prior)
           (s260-binding-agrees-p (s260-idle-inputs) (s260-driving-env prior 0 1 1 fixed)))
  :hints (("Goal" :use (s260-checked-idle-keys s260-released-idle-pins-agree
               (:instance s260-internal-bindings-see-prior (bits (s260-idle-invariant-bits)) (level 0) (rst 1) (rx 1))
               (:instance s260-identity-bindings-append (a '(("clk" . 0) ("rst_n" . 1) ("uart_rx" . 1))) (b (s260-idle-invariant-bits))
                          (env (s260-driving-env prior 0 1 1 fixed))))
           :in-theory (union-theories '(s260-idle-inputs (:e true-listp)) (theory 'minimal-theory)))))
(defthmd s260-idle-invariant-after-reset
  (implies (4vec-p rx)
    (s260-binding-agrees-p (s260-idle-invariant-bits) (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed))))
  :hints (("Goal" :use (s260-reset-and-idle-successors-checked s260-low-driving-agrees
             (:instance s260-next-bits-follow (bits (s260-idle-invariant-bits)) (next (car (s260-machine))) (rst 0) (bindings *s260-reset-low-pins*)))
           :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-idle-invariant-closed
  (implies (s260-binding-agrees-p (s260-idle-invariant-bits) prior)
    (s260-binding-agrees-p (s260-idle-invariant-bits) (mv-nth 0 (s260-instrumented-rise prior '(1 1) fixed))))
  :hints (("Goal" :use (s260-reset-and-idle-successors-checked s260-idle-sample-bindings
             (:instance s260-next-bits-follow (bits (s260-idle-invariant-bits)) (next (car (s260-machine))) (rst 1) (rx 1) (bindings (s260-idle-inputs))))
           :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) (:e 4vec-p) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defund s260-idle-low-words () (cons 1 (repeat (len (cdr (s260-reset-observer-paths))) 0)))
(defthmd s260-idle-pin-equations-checked
  (and (s260-projected-paths-known-p (s260-reset-observer-paths) (s260-instrumented-ports))
       (s260-projected-paths-known-p (s260-idle-post-keys) (s260-instrumented-ports))
       (integer-listp (s260-idle-low-words))
       (equal (s260-idle-controls (s260-reset-observer-paths) nil) (s260-idle-low-words))
       (equal (s260-idle-controls (s260-idle-post-keys) t) '(1 0 0 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-idle-controls) (:e s260-reset-observer-paths) (:e s260-idle-low-words)
                   (:e s260-idle-post-keys) (:e s260-projected-paths-known-p) (:e s260-instrumented-ports) (:e integer-listp))
                               (theory 'minimal-theory)))))
(defthmd s260-idle-observed-port-values
  (implies (and (s260-binding-agrees-p (s260-idle-invariant-bits) prior)
                (s260-projected-paths-known-p paths (s260-instrumented-ports)) (integer-listp words)
                (equal (s260-idle-controls paths rise) words))
    (let ((edge (s260-instrumented-rise prior '(1 1) fixed)))
      (equal (s260-port-values paths (if rise (mv-nth 2 edge) (mv-nth 1 edge))) words)))
  :hints (("Goal" :cases (rise) :use (s260-idle-sample-bindings
            (:instance s260-evaluate-list-of-integers (env (s260-driving-env prior 0 1 1 fixed)))
            (:instance s260-specialized-expressions-denote (bindings (s260-idle-inputs))
                       (xs (if rise (s260-raised-expressions (s260-port-rhses paths (s260-instrumented-ports)) (car (s260-machine)))
                                  (s260-port-rhses paths (s260-instrumented-ports)))) (env (s260-driving-env prior 0 1 1 fixed)))
            (:instance s260-raised-expressions-denote (xs (s260-port-rhses paths (s260-instrumented-ports))) (next (car (s260-machine))) (rx 1) (rst 1))
            (:instance s260-projected-expressions-denote (table (s260-instrumented-ports)) (env (s260-driving-env prior 0 1 1 fixed)))
            (:instance s260-projected-expressions-denote (table (s260-instrumented-ports))
                    (env (s260-driving-env (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 1 1 fixed)) 1 1 1 fixed))))
           :in-theory (union-theories '(s260-idle-controls s260-instrumented-rise mv-nth (:e zp) (:e 4vec-p)
                        (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-quiescent-rising-edge-samples
  (implies (s260-binding-agrees-p (s260-idle-invariant-bits) prior)
    (let ((edge (s260-instrumented-rise prior '(1 1) fixed)))
      (and (equal (s260-port-values (s260-reset-observer-paths) (mv-nth 1 edge)) (s260-idle-low-words))
           (equal (s260-port-values (s260-idle-post-keys) (mv-nth 2 edge)) '(1 0 0 0)))))
  :hints (("Goal" :use (s260-idle-pin-equations-checked
             (:instance s260-idle-observed-port-values (paths (s260-reset-observer-paths)) (rise nil) (words (s260-idle-low-words)))
             (:instance s260-idle-observed-port-values (paths (s260-idle-post-keys)) (rise t) (words '(1 0 0 0))))
           :in-theory (union-theories '((:e integer-listp)) (theory 'minimal-theory)))))
