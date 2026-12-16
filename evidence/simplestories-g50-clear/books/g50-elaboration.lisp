(in-package "SV")
(include-book "g50-file-digests"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "g50-checked-solver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "g50-input-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil)
(acl2::set-slow-alist-action nil)
(value-triple (acl2::set-max-mem (* 32 (expt 2 30))))

(encapsulate nil
 (local
  (defconsts (*g50-vl* *g50-read-pins* state)
    (b* ((files (strip-cars *g50-input-pins*))
         ((mv (vl::vl-loadresult parsed) state)
          (vl::vl-load (vl::make-vl-loadconfig :start-files files
                                          :defines (vl::vl-make-initial-defines (list "VERILATOR"))))))
      (mv parsed.design (kvj-read-and-pinned files parsed.filemap) state))))
 (local
  (defconsts (*g50-raw* *g50-good*)
    (b* (((mv err rtl good &) (vl::vl-design->sv-design
                                "board1_private_shared_uart_core" *g50-vl* (vl::make-vl-simpconfig))))
      (and err (raise "~@0~%" err))
      (mv rtl good))))
 (make-event `(defconst *g50-board-design* ',*g50-raw*))
 (make-event `(defconst *g50-board-pins* ',*g50-read-pins*))
 (make-event `(defconst *g50-translated-count* ',(len (vl::vl-design->mods *g50-good*)))))

(defun g50-module (name)
  (cdr (assoc-equal name (design->modalist *g50-board-design*))))
(defconst *g50-uart* "board1_private_shared_uart_core")
(defconst *g50-wrapper* "board1_context2048_shared_token_probe$AUTH_BANKS=4")

(defthm c070-board-g50-the-pinned-protected-four-bank-uart-source-elaborates
  (and (equal *g50-board-pins* *g50-input-pins*)
       (equal (design->top *g50-board-design*) *g50-uart*)
       (posp *g50-translated-count*)
       (equal (cdr (assoc-equal "u_machine" (module->insts (g50-module *g50-uart*)))) *g50-wrapper*)
       (equal (cdr (assoc-equal "u_kv_integrity" (module->insts (g50-module *g50-wrapper*))))
              "board1_kv_integrity_guard$DDR_TIMEOUT_CYCLES=50000000"))
  :rule-classes nil)
