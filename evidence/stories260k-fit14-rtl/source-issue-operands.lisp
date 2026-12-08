(in-package "SV")
(include-book "source-register-carry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "operands/operands" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Match the four 64-bit issue buses on the live core to the operand ports.
; The per-PC check below preserves the reference instruction's argument order.
(defund s260-operand-equations () (s14-decode-rhs *s14-issue-arg-fields* nil))
(defund s260-operand-sources () (cons "pc" (cons "ii" (strip-cadrs *s14-operand-ports*))))
(defund s260-operand-paths () (s260-child-paths '("core") (s260-operand-sources)))
(defund s260-operand-outputs () (s260-child-paths '("core") (strip-cars *s14-issue-arg-fields*)))
(defthmd s260-checked-physical-operands
  (s260-projected-circuit-okp (s260-operand-outputs) (s260-operand-paths) (s260-operand-sources)
      (s260-operand-equations) (cadr (s260-machine)) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-operand-outputs)
                      (:e s260-operand-paths) (:e s260-operand-sources) (:e s260-operand-equations) (:e s260-machine) (:e car) (:e cdr))
                      (theory 'minimal-theory)))))

(defund s260-instruction-arguments (pc)
  (s14-expected-issue-args (cddr (nth pc *s14-pc-insns*)) 4))
(defund s260-operand-row-okay (pc)
  (s260-release-agrees (s260-specialize-expressions (s260-operand-equations) (list (cons "pc" pc)))
                       (s260-instruction-arguments pc)))
(defun s260-operand-rows-okay (n)
  (if (zp n) t (and (s260-operand-row-okay (1- n)) (s260-operand-rows-okay (1- n)))))
(defthmd s260-verified-all-operand-rows
  (s260-operand-rows-okay 104)
  :hints (("Goal" :in-theory (union-theories '((:e s260-operand-rows-okay)) (theory 'minimal-theory)))))
(defthmd s260-any-operand-row
  (implies (and (s260-operand-rows-okay n) (natp pc) (< pc (nfix n))) (s260-operand-row-okay pc))
  :hints (("Goal" :induct (s260-operand-rows-okay n) :in-theory (disable s260-operand-row-okay))))
(defthmd s260-sampled-pc-agrees-with-itself
  (implies (and (natp pc) (equal pc (svex-env-lookup "pc" env)))
    (s260-binding-agrees-p (list (cons "pc" pc)) env))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p))))
(defthmd s260-operand-instruction-values
  (implies (and (equal pc (svex-env-lookup "pc" env)) (natp pc) (< pc 104))
           (equal (svexlist-eval (s260-operand-equations) env) (svexlist-eval (s260-instruction-arguments pc) env)))
  :hints (("Goal" :use (s260-verified-all-operand-rows (:instance s260-any-operand-row (n 104))
                       s260-sampled-pc-agrees-with-itself
                       (:instance s260-identical-register-words-denote
                         (xs (s260-specialize-expressions (s260-operand-equations) (list (cons "pc" pc))))
                         (ys (s260-instruction-arguments pc))))
           :in-theory (union-theories '(s260-operand-row-okay s260-specialized-expressions-denote (:e nfix))
                                     (theory 'minimal-theory)))))
(defund s260-operand-pin-env (pre) (pairlis$ (s260-operand-sources) (s260-port-values (s260-operand-paths) pre)))
(defthmd s260-operand-env-starts-at-pc
  (equal (svex-env-lookup "pc" (s260-operand-pin-env pre)) (svex-env-lookup (make-svar :name '("core" . "pc")) pre))
  :hints (("Goal" :expand ((:free (x y) (pairlis$ (cons "pc" x) y))
                           (:free (x) (s260-port-values (cons '("core" . "pc") x) pre)))
           :in-theory (e/d (s260-operand-pin-env svex-env-lookup) (pairlis$ s260-port-values)))))
(defthmd s260-physical-operand-mux
  (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
    (let ((pre (mv-nth 1 (s260-service-rise prior pins fixed))))
      (equal (s260-port-values (s260-operand-outputs) pre) (svexlist-eval (s260-operand-equations) (s260-operand-pin-env pre)))))
  :hints (("Goal" :use (s260-checked-physical-operands
               (:instance s260-clocked-combinational-ports (outputs (s260-operand-outputs)) (inputs (s260-operand-paths))
                          (locals (s260-operand-sources)) (exprs (s260-operand-equations))))
          :in-theory (union-theories '(s260-operand-pin-env) (theory 'minimal-theory)))))
(defthm stories260k-rtl-issue-arguments-select-each-reference-operand-in-order
  (let* ((pre (mv-nth 1 (s260-service-rise prior pins fixed)))
         (pc (svex-env-lookup (make-svar :name '("core" . "pc")) pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (natp pc) (< pc 104))
      (equal (s260-port-values (s260-operand-outputs) pre)
             (svexlist-eval (s14-expected-issue-args (cddr (nth pc *s14-pc-insns*)) 4) (s260-operand-pin-env pre)))))
  :hints (("Goal" :use (s260-physical-operand-mux
               (:instance s260-operand-instruction-values (env (s260-operand-pin-env (mv-nth 1 (s260-service-rise prior pins fixed))))
                 (pc (svex-env-lookup (make-svar :name '("core" . "pc")) (mv-nth 1 (s260-service-rise prior pins fixed))))))
           :in-theory (union-theories '(s260-operand-env-starts-at-pc s260-instruction-arguments) (theory 'minimal-theory))))
  :rule-classes nil)
