(in-package "SV")
(include-book "fit03-source"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-declaration (name declarations)
  (if (endp declarations) nil
    (if (equal (vl::vl-vardecl->name (car declarations)) name)
        (car declarations)
      (s03-declaration name (cdr declarations)))))

(defun s03-initial-value (name module)
  (let* ((decl (s03-declaration name (vl::vl-module->vardecls module)))
         (value (and decl (vl::vl-vardecl->initval decl))))
    (cond ((not decl) :missing)
          ((not value) :unassigned)
          ((and (eq (vl::vl-rhs-kind value) :vl-rhsexpr)
                (vl::vl-expr-resolved-p (vl::vl-rhsexpr->guts value)))
           (vl::vl-resolved->val (vl::vl-rhsexpr->guts value)))
          (t :unknown-initializer))))

(defun s03-readmemh-p (stmt file name)
  (and (eq (vl::vl-stmt-kind stmt) :vl-callstmt)
       (vl::vl-callstmt->systemp stmt)
       (not (vl::vl-callstmt->voidp stmt))
       (equal (vl::vl-callstmt->id stmt) (vl::vl-idscope "$readmemh"))
       (let ((args (vl::vl-callstmt->args stmt)))
         (and (equal (len args) 2)
              (equal (first args) (vl::make-vl-literal :val (vl::make-vl-string :value file)))
              (vl::vl-idexpr-p (second args))
              (equal (vl::vl-idexpr->name (second args)) name)))))

(defun s03-initial-declarations-event (state)
  (declare (xargs :stobjs state :mode :program))
  (b* (((mv (vl::vl-loadresult src) state)
        (vl::vl-load (vl::make-vl-loadconfig
                      :start-files '("hdl/boundary.sv" "hdl/sampler.sv" "hdl/fixed_uart_tx.sv")
                      :defines (vl::vl-make-initial-defines '("SYNTHESIS")))))
       (modules (vl::vl-design->mods src.design))
       (boundary (vl::vl-find-module "stories260k_boundary" modules))
       (sampler (vl::vl-find-module "stories260k_sampler" modules))
       (tx (vl::vl-find-module "fixed_uart_tx" modules))
       (init (vl::vl-module->initials sampler))
       ((unless (and boundary sampler tx (not (vl::vl-module->initials boundary))
                     (equal (len init) 1)
                     (s03-readmemh-p (vl::vl-initial->stmt (car init))
                                     "sample-exp.hex" "exp_rom")))
        (er soft 's03-initial-declarations-event "Unexpected fit03 startup or sampler ROM declaration."))
       (boundary-values (list (s03-initial-value "lock_sync" boundary)
                              (s03-initial-value "button_sync" boundary)
                              (s03-initial-value "service_rst_n" boundary)))
       (tx-values (list (s03-initial-value "busy_q" tx)
                        (s03-initial-value "shift_q" tx))))
    (value `(defconst *s03-parsed-startup* '(,boundary-values ,tx-values)))))

(make-event (s03-initial-declarations-event state))

(defthm stories260k-fit03-source-parsed-initial-declarations
  (equal *s03-parsed-startup* '((0 3 0) (:unassigned :unassigned)))
  :rule-classes nil)

; The source elaboration checked equality of the boundary module, including
; its resolved service aliases. The shared clock equations therefore use
; the same pins and state as the exact fit03 boundary.
(defun s03-boundary-before-first-rise (fall-first button lock)
  (let ((initial (car *s03-parsed-startup*)))
    (if fall-first (s14-boundary-half initial 0 button lock) initial)))

(local (defthm s03-initial-fall-preserves-declaration-values
  (implies (and (bitp button) (bitp lock))
           (equal (s14-boundary-half (car *s03-parsed-startup*) 0 button lock)
                  (car *s03-parsed-startup*)))
  :hints (("Goal" :cases ((equal button 1) (equal lock 1))
           :in-theory (enable bitp)))))

(defthm stories260k-fit03-source-first-two-rises-sample-reset
  (implies (and (bitp before-button) (bitp before-lock) (bitp first-button) (bitp first-lock))
    (let* ((initial (s03-boundary-before-first-rise fall-first before-button before-lock))
           (rise (s14-boundary-half initial 1 first-button first-lock))
           (fall (s14-boundary-half rise 0 first-button first-lock)))
      (and (equal (caddr initial) 0) (equal (caddr fall) 0))))
  :hints (("Goal"
           :use ((:instance s14-button-and-lock-qualification
                            (old-lock 0) (old-button 3) (old-reset 0)
                            (button first-button) (lock first-lock)))
           :in-theory (e/d (s03-boundary-before-first-rise bitp) (s14-boundary-half))))
  :rule-classes nil)

(defconst *s03-tx-fields* '(("busy_q" 1) ("shift_q" 10)))
(defconst *s03-tx-module* (nth 5 *s03-source-modules*))
(defconst *s03-tx-output* (s14-module-driver "serial_o" 1 *s03-tx-module*))
(defconst *s03-tx-registers* (s14-module-equations *s03-tx-fields* *s03-tx-module*))

(defun s03-source-tx-under-reset (old-clock clock last-reset busy shift)
  (let* ((env (append (list (cons "clk" clock) (s14-old-pin "clk" old-clock)
                            (cons "rst_n" 0) (s14-old-pin "rst_n" last-reset))
                      (s14-field-env *s03-tx-fields* (list busy shift))))
         (next (svexlist-eval *s03-tx-registers* env)))
    (svex-eval *s03-tx-output* (pairlis$ '("busy_q" "shift_q") next))))

(defthm stories260k-fit03-source-tx-can-be-unknown-before-first-edge
  (equal (s03-source-tx-under-reset 0 0 0 (4vec-x) (4vec-x)) (4vec 1 0))
  :rule-classes nil)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm stories260k-fit03-source-reset-edge-establishes-idle-tx
  (and (equal (s03-source-tx-under-reset 0 1 0 busy shift) 1)
       (equal (s03-source-tx-under-reset 0 0 1 busy shift) 1))
  :rule-classes nil)
