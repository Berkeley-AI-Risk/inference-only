(in-package "SV")
(include-book "source-register-carry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "scalar-banks/scalar-banks" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; A scalar has a stored value and a separate operand register clocked by its
; fetch enable. Both post-edge words are observed on the complete service.

(defund s260-scalar-old-names () (s14-scalar-stored-words *s14-scalar-bank-list*))
(defund s260-scalar-store-fields () (list* "pc" "store" "result" (s260-scalar-old-names)))
(defund s260-scalar-names (banks)
  (if (endp banks) nil (cons (cadr (assoc-eq (caar banks) *s14-operand-ports*)) (s260-scalar-names (cdr banks)))))
(defund s260-scalar-stored-expression ()
  (let ((scope (acons "clk" 0 (s14-symbolic-wires (s260-scalar-store-fields)))))
    (s14-scalar-write-row *s14-scalar-bank-list* (acons "clk" 1 (s14-delay scope)))))
(defund s260-scalar-capture-fields ()
  (append (strip-cadrs *s14-scalar-bank-list*) (s260-scalar-old-names) (s260-scalar-names *s14-scalar-bank-list*)))
(defun s260-scalar-capture-expression (banks)
  (if (endp banks) nil
    (b* (((list bank gate & stored width) (car banks)) (held (cadr (assoc-eq bank *s14-operand-ports*))))
      (cons (svex-call 'concat (list width (svex-call '?* (list gate stored held)) 0))
            (s260-scalar-capture-expression (cdr banks))))))
(defund s260-scalar-equations-okp (storep)
  (let* ((fields (if storep (s260-scalar-store-fields) (s260-scalar-capture-fields)))
         (outputs (if storep (s260-scalar-old-names) (s260-scalar-names *s14-scalar-bank-list*)))
         (exprs (if storep (s260-scalar-stored-expression) (s260-scalar-capture-expression *s14-scalar-bank-list*))))
    (s260-projected-successor-okp (s260-child-paths '("core") outputs) (s260-child-paths '("core") fields) fields exprs
                                  (cadr (s260-machine)) (car (s260-machine)))))

(defthmd s260-all-scalar-bank-equations
   (and (s260-scalar-equations-okp t) (s260-scalar-equations-okp nil))
   :hints (("Goal" :in-theory (union-theories '((:e s260-scalar-equations-okp)) (theory 'minimal-theory)))))
(defund s260-scalar-env (storep pre)
  (let ((fields (if storep (s260-scalar-store-fields) (s260-scalar-capture-fields))))
    (pairlis$ fields (s260-port-values (s260-child-paths '("core") fields) pre))))
(defthm stories260k-rtl-nine-scalar-registers-store-results-and-capture-the-enabled-operands
  (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
    (let* ((edge (s260-service-rise prior pins fixed)) (pre (mv-nth 1 edge)) (post (mv-nth 2 edge)))
      (and (equal (s260-port-values (s260-child-paths '("core") (s260-scalar-old-names)) post)
                  (svexlist-eval (s260-scalar-stored-expression) (s260-scalar-env t pre)))
           (equal (s260-port-values (s260-child-paths '("core") (s260-scalar-names *s14-scalar-bank-list*)) post)
                  (svexlist-eval (s260-scalar-capture-expression *s14-scalar-bank-list*) (s260-scalar-env nil pre))))))
  :hints (("Goal" :use (s260-all-scalar-bank-equations
           (:instance s260-clocked-register-ports (outputs (s260-child-paths '("core") (s260-scalar-old-names)))
                      (inputs (s260-child-paths '("core") (s260-scalar-store-fields))) (locals (s260-scalar-store-fields)) (exprs (s260-scalar-stored-expression)))
           (:instance s260-clocked-register-ports (outputs (s260-child-paths '("core") (s260-scalar-names *s14-scalar-bank-list*)))
                      (inputs (s260-child-paths '("core") (s260-scalar-capture-fields))) (locals (s260-scalar-capture-fields)) (exprs (s260-scalar-capture-expression *s14-scalar-bank-list*))))
           :in-theory (union-theories '(s260-scalar-equations-okp s260-scalar-env) (theory 'minimal-theory))))
  :rule-classes nil)
(defun s260-scalar-pc-bindings (pc store) (list (cons "pc" pc) (cons "store" store)))
(defund s260-scalar-row (pc store)
  (s260-release-agrees (s260-specialize-expressions (s260-scalar-stored-expression) (s260-scalar-pc-bindings pc store))
                       (s14-scalar-write-at pc store)))
(defun s260-scalar-rows (n)
  (if (zp n) t (and (s260-scalar-row (1- n) 1) (s260-scalar-row (1- n) 0) (s260-scalar-rows (1- n)))))
(defthmd s260-scalar-rows-verified (s260-scalar-rows 104)
  :hints (("Goal" :in-theory (union-theories '((:e s260-scalar-rows)) (theory 'minimal-theory)))))
(defthmd s260-scalar-rows-at-pc
  (implies (and (s260-scalar-rows n) (bitp store) (natp pc) (< pc (nfix n))) (s260-scalar-row pc store))
  :hints (("Goal" :induct (s260-scalar-rows n) :in-theory (e/d (bitp) (s260-scalar-row)))))
(defthmd s260-scalar-pc-pins-match
  (implies (and (natp pc) (bitp store) (equal pc (svex-env-lookup "pc" env)) (equal store (svex-env-lookup "store" env)))
    (s260-binding-agrees-p (s260-scalar-pc-bindings pc store) env))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p s260-scalar-pc-bindings bitp))))
(defthmd s260-scalar-store-at-pc
  (implies (and (natp pc) (< pc 104) (bitp store) (equal pc (svex-env-lookup "pc" env)) (equal store (svex-env-lookup "store" env)))
    (equal (svexlist-eval (s260-scalar-stored-expression) env)
           (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list* (caadr (nth pc *s14-pc-insns*)) store) env)))
  :hints (("Goal" :use (s260-scalar-rows-verified (:instance s260-scalar-rows-at-pc (n 104)) s260-scalar-pc-pins-match
                        (:instance s260-identical-register-words-denote (xs (s260-specialize-expressions (s260-scalar-stored-expression) (s260-scalar-pc-bindings pc store)))
                                   (ys (s14-scalar-write-at pc store))) s14-scalar-writes-follow-the-instruction)
           :in-theory (union-theories '(s260-scalar-row s260-specialized-expressions-denote (:e nfix)) (theory 'minimal-theory)))))
(defthmd s260-scalar-numeric-ports
  (let ((env (s260-scalar-env t pre)))
    (and (equal (svex-env-lookup "pc" env) (svex-env-lookup (make-svar :name '("core" . "pc")) pre))
         (equal (svex-env-lookup "store" env) (svex-env-lookup (make-svar :name '("core" . "store")) pre))))
  :hints (("Goal" :in-theory (enable s260-scalar-env s260-scalar-store-fields s260-scalar-old-names
                                     s260-child-paths s260-port-values svex-env-lookup))))
(defthm stories260k-rtl-scalar-stores-update-only-the-decoded-destination
  (let* ((edge (s260-service-rise prior pins fixed)) (pre (mv-nth 1 edge)) (post (mv-nth 2 edge))
         (pc (svex-env-lookup (make-svar :name '("core" . "pc")) pre))
         (store (svex-env-lookup (make-svar :name '("core" . "store")) pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (natp pc) (< pc 104) (bitp store))
      (equal (s260-port-values (s260-child-paths '("core") (s260-scalar-old-names)) post)
             (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list* (caadr (nth pc *s14-pc-insns*)) store) (s260-scalar-env t pre)))))
  :hints (("Goal" :use (stories260k-rtl-nine-scalar-registers-store-results-and-capture-the-enabled-operands
                         (:instance s260-scalar-store-at-pc (env (s260-scalar-env t (mv-nth 1 (s260-service-rise prior pins fixed))))
                           (pc (svex-env-lookup (make-svar :name '("core" . "pc")) (mv-nth 1 (s260-service-rise prior pins fixed))))
                           (store (svex-env-lookup (make-svar :name '("core" . "store")) (mv-nth 1 (s260-service-rise prior pins fixed))))))
           :in-theory (union-theories '(s260-scalar-numeric-ports) (theory 'minimal-theory))))
  :rule-classes nil)
