(in-package "SV")
(include-book "board-pins" :dir :fit14-source-front
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s260-source-loadconfig*
  (vl::make-vl-loadconfig
          :start-files '("hdl/board.sv" "hdl/boundary.sv" "hdl/service.sv"
            "hdl/fixed_uart_rx.sv" "hdl/fixed_uart_tx.sv" "hdl/gowin_pll.v"
            "hdl/gowin_pll_mod.v" "hdl/pll_init.v" "hdl/core.sv" "hdl/cluster-mul.sv"
            "hdl/board0_exact_rne_div_signed64_iterative.sv"
            "hdl/board0_exact_isqrt_u45_iterative.sv"
            "hdl/board1_fixed_attention_exp_lut_sync.sv" "hdl/board-primitives.sv")
          :include-dirs '("hdl") :search-path '("hdl")
          :defines (vl::vl-make-initial-defines '("SYNTHESIS"))))

; VL's source AST retains declaration initializers and initial blocks that
; the clocked SVEX transition omits. Inspect them before simplification.
(defun s260-declaration (name decls)
  (if (endp decls) nil
    (if (equal name (vl::vl-vardecl->name (car decls))) (car decls)
      (s260-declaration name (cdr decls)))))

(defun s260-declaration-initial (name mod)
  (let* ((decl (s260-declaration name (vl::vl-module->vardecls mod)))
         (rhs (and decl (vl::vl-vardecl->initval decl))))
    (cond ((not decl) :missing)
          ((not rhs) :unassigned)
          ((and (eq (vl::vl-rhs-kind rhs) :vl-rhsexpr)
                (vl::vl-expr-resolved-p (vl::vl-rhsexpr->guts rhs)))
           (vl::vl-resolved->val (vl::vl-rhsexpr->guts rhs)))
          (t :other))))

(defun s260-readmemh-p (stmt file dest)
  (and (eq (vl::vl-stmt-kind stmt) :vl-callstmt)
       (vl::vl-callstmt->systemp stmt)
       (not (vl::vl-callstmt->voidp stmt))
       (equal (vl::vl-callstmt->id stmt) (vl::vl-idscope "$readmemh"))
       (let ((args (vl::vl-callstmt->args stmt)))
         (and (equal (len args) 2)
              (equal (car args) file)
              (vl::vl-idexpr-p (cadr args))
              (equal (vl::vl-idexpr->name (cadr args)) dest)))))

(defun s260-uart-startup-guard (tx)
  (b* ((initials (vl::vl-module->initials tx))
       ((unless (equal (len initials) 1)) nil)
       (block (vl::vl-initial->stmt (car initials)))
       ((unless (and (eq (vl::vl-stmt-kind block) :vl-blockstmt)
                     (eq (vl::vl-blockstmt->blocktype block) :vl-beginend)
                     (not (vl::vl-blockstmt->vardecls block)))) nil)
       (stmts (vl::vl-blockstmt->stmts block))
       ((unless (and (equal (len stmts) 1) (eq (vl::vl-stmt-kind (car stmts)) :vl-ifstmt))) nil)
       (test (vl::vl-ifstmt->condition (car stmts)))
       (no (vl::vl-ifstmt->falsebranch (car stmts))))
    (and (eq (vl::vl-stmt-kind no) :vl-nullstmt)
         (eq (vl::vl-expr-kind test) :vl-binary)
         (eq (vl::vl-binary->op test) :vl-binary-lt)
         (vl::vl-idexpr-p (vl::vl-binary->left test))
         (equal (vl::vl-idexpr->name (vl::vl-binary->left test)) "CLKS_PER_BIT")
         (vl::vl-expr-resolved-p (vl::vl-binary->right test))
         (equal (vl::vl-resolved->val (vl::vl-binary->right test)) 4))))

(defun s260-source-declarations (state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((mv (vl::vl-loadresult src) state)
        (vl::vl-load *s260-source-loadconfig*))
       (mods (vl::vl-design->mods src.design))
       (boundary (vl::vl-find-module "stories260k_boundary" mods))
       (tx (vl::vl-find-module "fixed_uart_tx" mods))
       (core (vl::vl-find-module "stories260k_core" mods))
       (initials (vl::vl-module->initials core))
       (fname (vl::make-vl-literal :val (vl::make-vl-string :value "weights.hex")))
       ((unless (and boundary tx core (not (vl::vl-module->initials boundary))
                     (s260-uart-startup-guard tx)
                     (equal (cdr (assoc-equal "tx" (module->insts *s14-service*)))
                            "fixed_uart_tx$CLKS_PER_BIT=234")
                     (equal (len initials) 1)
                     (s260-readmemh-p (vl::vl-initial->stmt (car initials)) fname "weight_rom")))
        (er soft 's260-source-declarations "Unexpected boundary, UART startup process, or core ROM initialization."))
       (facts (list (s260-declaration-initial "lock_sync" boundary)
                    (s260-declaration-initial "button_sync" boundary)
                    (s260-declaration-initial "service_rst_n" boundary)
                    (s260-declaration-initial "busy_q" tx)
                    (s260-declaration-initial "shift_q" tx))))
    (value `(defconst *s260-declaration-values* ',facts))))

(make-event (s260-source-declarations state))
(defthm stories260k-rtl-boundary-and-uart-initial-declarations
  (equal *s260-declaration-values* '(0 3 0 :unassigned :unassigned))
  :rule-classes nil)
