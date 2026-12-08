(in-package "SV")
(include-book "source-serial" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s260-released-inputs (next)
  (let ((keys (s260-path-keys *s260-fixed-input-paths*)))
    (list* '("clk" . 0) '("rst_n" . 1) '("uart_rx" . 1)
           (append (pairlis$ keys (svarlist->svexes keys)) next))))
(defund s260-released-regs (xs next)
  (let* ((released (s260-specialize-expressions xs '(("clk" . 0) ("rst_n" . 1) ("uart_rx" . 1))))
         (bindings (s260-released-inputs next)))
    (with-fast-alist bindings (svexlist-rewrite-top (svexlist-subst-memo released bindings)))))
(defun s260-release-agrees (xs ys)
 (if (atom xs) (not ys)
    (and (consp ys) (or (hons-equal (car xs) (car ys)) (s260-four-state-equal-p (car xs) (car ys)))
         (s260-release-agrees (cdr xs) (cdr ys)))))
(defund s260-high-regs-preserved-p (paths table next)
  (let* ((exprs (s260-port-rhses paths table))
         (release (s260-released-regs exprs next))
         (pins '(("clk" . 1))))
    (and (s260-projected-paths-known-p paths table)
         (s260-release-agrees (s260-specialize-expressions release pins)
                              (s260-specialize-expressions exprs pins)))))
(defund s260-low-regs-ignore-rx-p (paths table)
  (let* ((exprs (s260-port-rhses paths table)) (pins '(("clk" . 0) ("rst_n" . 1))))
    (and (s260-projected-paths-known-p paths table)
         (s260-release-agrees (s260-specialize-expressions exprs pins)
                              (s260-specialize-expressions exprs (cons '("uart_rx" . 1) pins))))))

(defthmd s260-identical-register-words-denote
  (implies (s260-release-agrees xs ys)
           (equal (svexlist-eval xs env) (svexlist-eval ys env)))
  :hints (("Goal" :induct (s260-release-agrees xs ys)
           :in-theory (e/d (s260-four-state-equal-denotes svexlist-eval) (s260-four-state-equal-p)))))
(defthmd s260-eval-release-prefix
  (equal (svex-alist-eval
          (list* '("clk" . 0) '("rst_n" . 1) '("uart_rx" . 1) rest) env)
         (list* '("clk" . 0) '("rst_n" . 1) '("uart_rx" . 1) (svex-alist-eval rest env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-eval svex-kind svex-quote->val))))
(defthmd s260-released-input-denotation
  (let ((env (s260-driving-env before level rst rx fixed)))
    (equal (svex-alist-eval (s260-released-inputs next) env)
           (s260-driving-env (svex-alist-eval next env) 0 1 1 fixed)))
  :hints (("Goal" :use ((:instance s260-identity-config-denotes (prior before)))
           :expand ((:free (state) (s260-driving-env state 0 1 1 fixed)))
           :in-theory (union-theories '(s260-released-inputs s260-eval-release-prefix
                            svex-alist-eval-of-append) (theory 'minimal-theory))))
  :otf-flg t)
(defthmd s260-released-driving-agrees
  (s260-binding-agrees-p '(("clk" . 0) ("rst_n" . 1) ("uart_rx" . 1))
                         (s260-driving-env prior 0 1 1 fixed))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p s260-driving-env svex-env-lookup))))
(defthmd s260-released-regs-denote
  (let ((env (s260-driving-env before level rst rx fixed)))
    (equal (svexlist-eval (s260-released-regs xs next) env)
           (svexlist-eval xs (s260-driving-env (svex-alist-eval next env) 0 1 1 fixed))))
  :hints (("Goal" :in-theory (union-theories '(s260-released-regs return-last svexlist-rewrite-top-correct
                     s260-substitution-preserves-shared-terms svexlist-eval-of-svexlist-subst
                     s260-released-input-denotation s260-specialized-expressions-denote
                     s260-released-driving-agrees) (theory 'minimal-theory)))))
(defthmd s260-register-carry-denotes
  (implies (s260-high-regs-preserved-p paths table next)
    (let* ((env (s260-driving-env before 1 rst rx fixed))
           (view (s260-driving-env (svex-alist-eval next env) 0 1 1 fixed)))
      (equal (s260-port-values paths (svex-alist-eval table view))
             (s260-port-values paths (svex-alist-eval table env)))))
  :hints (("Goal"
    :use ((:instance s260-identical-register-words-denote
           (env (s260-driving-env before 1 rst rx fixed))
           (xs (s260-specialize-expressions (s260-released-regs (s260-port-rhses paths table) next) '(("clk" . 1))))
           (ys (s260-specialize-expressions (s260-port-rhses paths table) '(("clk" . 1))))))
    :in-theory (union-theories '(s260-high-regs-preserved-p s260-released-regs-denote
                     s260-specialized-expressions-denote s260-driving-high-clock
                     s260-projected-expressions-denote) (theory 'minimal-theory)))))
(defthmd s260-shadowing-serial-pins
  (svex-envs-similar (append '(("uart_rx" . 1) ("clk" . 0) ("rst_n" . 1))
                             (s260-driving-env before 0 1 rx fixed))
                     (s260-driving-env before 0 1 1 fixed))
  :hints (("Goal" :in-theory (enable s260-driving-env svex-envs-similar svex-env-lookup))))
(defthmd s260-force-serial-pins
  (equal (svexlist-eval (s260-specialize-expressions exprs '(("uart_rx" . 1) ("clk" . 0) ("rst_n" . 1)))
                        (s260-driving-env before 0 1 rx fixed))
         (svexlist-eval exprs (s260-driving-env before 0 1 1 fixed)))
  :hints (("Goal" :in-theory (enable s260-specialize-expressions s260-shadowing-serial-pins
                                    svex-alist-eval svex-eval svex-kind svex-quote->val))))
(defthmd s260-driving-released-low-clock
  (s260-binding-agrees-p '(("clk" . 0) ("rst_n" . 1)) (s260-driving-env before 0 1 rx fixed))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p s260-driving-env svex-env-lookup))))
(defthmd s260-registers-ignore-serial-denotes
  (implies (s260-low-regs-ignore-rx-p paths table)
    (equal (s260-port-values paths (svex-alist-eval table (s260-driving-env before 0 1 rx fixed)))
           (s260-port-values paths (svex-alist-eval table (s260-driving-env before 0 1 1 fixed)))))
  :hints (("Goal" :use ((:instance s260-identical-register-words-denote
           (env (s260-driving-env before 0 1 rx fixed))
           (xs (s260-specialize-expressions (s260-port-rhses paths table) '(("clk" . 0) ("rst_n" . 1))))
           (ys (s260-specialize-expressions (s260-port-rhses paths table)
                           '(("uart_rx" . 1) ("clk" . 0) ("rst_n" . 1))))))
    :in-theory (union-theories '(s260-low-regs-ignore-rx-p s260-force-serial-pins s260-driving-released-low-clock
                  s260-specialized-expressions-denote s260-projected-expressions-denote)
                  (theory 'minimal-theory)))))
(defund s260-register-view (paths prior fixed)
  (b* (((mv & pre) (s260-service-half-clock prior 0 1 1 fixed)))
    (s260-port-values paths pre)))
(defthmd s260-saved-registers-match-last-edge
  (implies (s260-high-regs-preserved-p paths (cadr (s260-machine)) (car (s260-machine)))
    (let ((edge (s260-service-rise prior pins fixed)))
      (equal (s260-register-view paths (mv-nth 0 edge) fixed)
             (s260-port-values paths (mv-nth 2 edge)))))
  :hints (("Goal" :use ((:instance s260-register-carry-denotes
                  (table (cadr (s260-machine))) (next (car (s260-machine))) (rx (cadr pins)) (rst (car pins))
                  (before (mv-nth 0 (s260-service-half-clock prior 0 (car pins) (cadr pins) fixed)))))
           :in-theory (union-theories '(s260-register-view s260-service-rise s260-half-from-driving-env
                           mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-released-pre-matches-saved-registers
  (implies (and (s260-low-regs-ignore-rx-p paths (cadr (s260-machine))) (equal (car pins) 1))
    (equal (s260-port-values paths (mv-nth 1 (s260-service-rise prior pins fixed)))
           (s260-register-view paths prior fixed)))
  :hints (("Goal" :use ((:instance s260-registers-ignore-serial-denotes
                   (table (cadr (s260-machine))) (before prior) (rx (cadr pins))))
           :in-theory (union-theories '(s260-register-view s260-service-rise s260-half-from-driving-env
                        mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))


(defun s260-carried-register-paths (group)
  (if (eq group :cursor)
      (s260-child-paths '("core") '("busy" "fault" "pc" "age" "ii" "jj" "kk" "ell" "pos" "last_q"))
    (s260-serial-output-paths group)))
(defun s260-checked-register-groups (groups table next)
  (if (endp groups) t
    (let ((paths (s260-carried-register-paths (car groups))))
      (and (s260-high-regs-preserved-p paths table next)
           (s260-low-regs-ignore-rx-p paths table)
           (s260-checked-register-groups (cdr groups) table next)))))
(defconst *s260-registered-groups* '(:rx :parser :tx :serializer :length :cursor))
(defthmd s260-recorded-register-carry
  (s260-checked-register-groups *s260-registered-groups* (cadr (s260-machine)) (car (s260-machine)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-checked-register-groups) (:e s260-machine)
                                              (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-register-group-member
  (implies (and (member-equal group groups) (s260-checked-register-groups groups table next))
    (let ((paths (s260-carried-register-paths group)))
      (and (s260-high-regs-preserved-p paths table next)
           (s260-low-regs-ignore-rx-p paths table))))
  :hints (("Goal" :induct (len groups)
           :in-theory (union-theories '(s260-checked-register-groups member-equal endp (:induction len))
                                     (theory 'minimal-theory)))))
(defthm stories260k-rtl-clock-carries-serial-and-cursor-registers-into-the-following-sample
  (implies (member-equal group *s260-registered-groups*)
    (let* ((paths (s260-carried-register-paths group)) (edge (s260-service-rise prior pins fixed)))
      (and (equal (s260-register-view paths (mv-nth 0 edge) fixed)
                  (s260-port-values paths (mv-nth 2 edge)))
           (implies (equal (car pins) 1)
                    (equal (s260-port-values paths (mv-nth 1 edge))
                           (s260-register-view paths prior fixed))))))
  :hints (("Goal" :use (s260-recorded-register-carry
            (:instance s260-register-group-member (groups *s260-registered-groups*)
                       (table (cadr (s260-machine))) (next (car (s260-machine))))
            (:instance s260-saved-registers-match-last-edge (paths (s260-carried-register-paths group)))
            (:instance s260-released-pre-matches-saved-registers (paths (s260-carried-register-paths group))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
