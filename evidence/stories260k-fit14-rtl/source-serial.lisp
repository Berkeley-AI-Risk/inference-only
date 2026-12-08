(in-package "SV")
(include-book "source-successor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "service-io/service-io" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "serial-output/serial-output" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s260-formal-port-vars (names)
  (if (endp names) nil
     (cons (svex-var (car names)) (s260-formal-port-vars (cdr names)))))
(defun s260-uart-register-expressions (exprs fields names)
  (let* ((ports (append names (strip-cars fields)))
         (bindings (list* '("clk" . 1) (s14-old-pin "clk" 0)
                          '("rst_n" . "rst_n") (s14-old-pin "rst_n" "rst_n")
                          (s14-delay-vars (pairlis$ ports (s260-formal-port-vars ports))))))
    (with-fast-alist bindings (svexlist-rewrite-top (svexlist-subst-memo exprs bindings)))))
(defconst *s260-serial-groups* '(:dispatch :response :tx-input :tx-output :parser :rx :tx :serializer :length))
(defun s260-serial-nextp (key) (member-eq key '(:parser :rx :tx :serializer :length)))
(defund s260-serial-local-names (key)
  (case key
    ((:dispatch :parser) *s14-parser-inputs*)
    ((:response :length) *s14-table-signals*)
    ((:tx-input :serializer) *s14-reply-signals*)
    (:rx (append '("rst_n" "serial_i") (strip-cars *s14-rx-fields*)))
    (:tx (append '("rst_n" "byte_valid_i" "byte_i") (strip-cars *s14-tx-fields*)))
    (:tx-output (strip-cars *s14-tx-fields*))))
(defund s260-serial-input-paths (key)
  (case key
    ((:response :length) (append *s14-parser-inputs* '("winner" "cached" ("core" . "tape_addr"))))
    (:rx (append '("rst_n" "uart_rx") (s260-child-paths '("rx") (strip-cars *s14-rx-fields*))))
    (:tx (cons "rst_n" (s260-child-paths '("tx") (append '("byte_valid_i" "byte_i")
                                                         (strip-cars *s14-tx-fields*)))))
    (:tx-output (s260-child-paths '("tx") (strip-cars *s14-tx-fields*)))
    (otherwise (s260-serial-local-names key))))
(defund s260-serial-output-paths (key)
  (case key
    (:dispatch '("append_ok" "start" "clear" "respond"))
    (:response '("kind" "response_token"))
    (:length '("length" "cached"))
    (:tx-input '(("tx" . "byte_valid_i") ("tx" . "byte_i")))
    (:tx-output '("tx_ready" "uart_tx"))
    (:parser (strip-cars *s14-parser-fields*))
    (:rx (s260-child-paths '("rx") (strip-cars *s14-rx-fields*)))
    (:tx (s260-child-paths '("tx") (strip-cars *s14-tx-fields*)))
    (:serializer (strip-cars *s14-reply-fields*))))
(defund s260-serial-equations (key)
  (case key
    (:dispatch (cdr *s14-dispatch-eqs*))
    (:response *s14-reply-meta*)
    (:length *s14-table-state*)
    (:tx-input *s14-tx-child-eqs*)
    (:tx-output *s14-tx-outputs*)
    (:parser *s14-parser-eqs*)
    (:rx (s260-uart-register-expressions *s14-rx-eqs* *s14-rx-fields* '("serial_i")))
    (:tx (s260-uart-register-expressions *s14-tx-regs* *s14-tx-fields* '("byte_valid_i" "byte_i")))
    (:serializer *s14-serializer-eqs*)))
(defund s260-serial-group-okp (group table next)
  (let ((outputs (s260-serial-output-paths group)) (inputs (s260-serial-input-paths group))
        (locals (s260-serial-local-names group)) (exprs (s260-serial-equations group)))
    (if (s260-serial-nextp group)
        (s260-projected-successor-okp outputs inputs locals exprs table next)
      (s260-projected-circuit-okp outputs inputs locals exprs table '(("clk" . 0))))))

(defund s260-serial-group-holds (group pre post)
  (let ((actual (if (s260-serial-nextp group) post pre)))
    (equal (s260-port-values (s260-serial-output-paths group) actual)
           (svexlist-eval (s260-serial-equations group)
              (pairlis$ (s260-serial-local-names group)
                        (s260-port-values (s260-serial-input-paths group) pre))))))
(defthmd s260-serial-group-denotes
  (implies (and (s260-serial-group-okp group table next) (4vec-p rst) (4vec-p rx))
    (let* ((lo (s260-driving-env prior 0 rst rx fixed))
           (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed)))
      (s260-serial-group-holds group (svex-alist-eval table lo) (svex-alist-eval table hi))))
  :hints (("Goal"
    :use (s260-driving-low-clock
          (:instance s260-projected-circuit-denotes
              (outputs (s260-serial-output-paths group)) (inputs (s260-serial-input-paths group))
              (locals (s260-serial-local-names group)) (exprs (s260-serial-equations group))
              (env (s260-driving-env prior 0 rst rx fixed)) (pins '(("clk" . 0))))
          (:instance s260-projected-successor-denotes
              (outputs (s260-serial-output-paths group)) (inputs (s260-serial-input-paths group))
              (locals (s260-serial-local-names group)) (exprs (s260-serial-equations group))))
    :in-theory (union-theories '(s260-serial-group-okp s260-serial-group-holds)
                               (theory 'minimal-theory)))))
(defun s260-serial-equations-checked-p (groups table next)
  (if (endp groups) t
    (and (s260-serial-group-okp (car groups) table next)
         (s260-serial-equations-checked-p (cdr groups) table next))))
(defun s260-serial-equations-hold-p (groups pre post)
  (if (endp groups) t
    (and (s260-serial-group-holds (car groups) pre post)
         (s260-serial-equations-hold-p (cdr groups) pre post))))
(defthmd s260-serial-groups-denote
  (implies (and (s260-serial-equations-checked-p groups table next) (4vec-p rst) (4vec-p rx))
    (let* ((lo (s260-driving-env prior 0 rst rx fixed))
           (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed)))
      (s260-serial-equations-hold-p groups (svex-alist-eval table lo) (svex-alist-eval table hi))))
  :hints (("Goal" :induct (len groups)
           :in-theory (union-theories '(s260-serial-equations-checked-p s260-serial-equations-hold-p
                       s260-serial-group-denotes endp (:induction len)) (theory 'minimal-theory)))))
(defthmd s260-checked-whole-service-serial-equations
  (s260-serial-equations-checked-p *s260-serial-groups* (cadr (s260-machine)) (car (s260-machine)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e cdr)
                                    (:e s260-serial-equations-checked-p)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-serial-interface-is-the-uarts-parser-and-reply-machine
  (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
    (let ((edge (s260-service-rise prior pins fixed)))
      (s260-serial-equations-hold-p *s260-serial-groups* (mv-nth 1 edge) (mv-nth 2 edge))))
  :hints (("Goal" :use (s260-checked-whole-service-serial-equations
                 (:instance s260-serial-groups-denote (groups *s260-serial-groups*)
                   (rst (car pins)) (rx (cadr pins))
                   (table (cadr (s260-machine))) (next (car (s260-machine)))))
           :in-theory (union-theories '(s260-service-rise s260-half-from-driving-env
                           mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defun s260-serial-trace-p (rows)
  (if (endp rows) t
    (and (s260-serial-equations-hold-p *s260-serial-groups* (caar rows) (cadar rows))
         (s260-serial-trace-p (cdr rows)))))
(defthm stories260k-rtl-serial-interface-holds-on-every-binary-pin-history
  (implies (acl2::tp-pins-p pins)
           (s260-serial-trace-p (s260-source-trace pins prior fixed)))
  :hints (("Goal" :induct (s260-source-trace pins prior fixed)
           :in-theory (union-theories '(acl2::tp-pins-p s260-source-trace s260-serial-trace-p
                stories260k-rtl-serial-interface-is-the-uarts-parser-and-reply-machine
                bitp 4vec-p endp car-cons cdr-cons (:e 4vec-p))
                (theory 'minimal-theory)))))
