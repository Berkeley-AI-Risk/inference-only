(in-package "SV")
(include-book "source-checked-projection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-issue-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "addresses/addresses" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s260-address-fields (rows)
  (if (endp rows) nil (append (cdar rows) (s260-address-fields (cdr rows)))))
(defun s260-array-address-names (banks)
  (if (endp banks) nil (list* (cadar banks) (caddar banks) (s260-array-address-names (cdr banks)))))
(defund s260-address-output-paths ()
  (s260-child-paths '("core") (append '("weight_addr" ("rotary_rom" . "AD") "tape_addr" "exp_index")
                                     (s260-array-address-names *s14-bank-address-ports*))))
(defconst *s260-address-variables* '("pc" "ii" "jj" "kk" "ell" "pos" "token_operand" "arg0"))
(defund s260-address-input-paths () (s260-child-paths '("core") *s260-address-variables*))
(defund s260-address-rhs ()
  (b* ((env (s14-settle '(("weight_ii" 18) ("weight_jj" 18) ("weight_base" 18) ("weight_row" 18)
                          ("weight_col" 18) ("rotary_sine" 1)) nil)))
    (list* (s14-node "weight_addr" 18 env) (s14-node (make-svar :name '("rotary_rom" . "AD")) 14 env)
           (s14-node "tape_addr" 7 env) (s14-node "exp_index" 13 env)
           (s260-address-fields (s14-ordinary-addresses *s14-bank-address-ports* env)))))
(defund s260-address-table () *s14-address-rows*)
(defund s260-address-row-okp (pc)
  (s260-release-agrees (s260-specialize-expressions (s260-address-rhs) (list (cons "pc" pc)))
                       (s260-address-fields (nth pc (s260-address-table)))))
(defun s260-address-rows-okp (n)
  (if (zp n) t (and (s260-address-row-okp (1- n)) (s260-address-rows-okp (1- n)))))
(defthmd s260-checked-address-rows
  (s260-address-rows-okp 104)
  :hints (("Goal" :in-theory (union-theories '((:e s260-address-rows-okp)) (theory 'minimal-theory)))))
(defthmd s260-selected-address-row
  (implies (and (s260-address-rows-okp n) (natp pc) (< pc (nfix n))) (s260-address-row-okp pc))
  :hints (("Goal" :induct (s260-address-rows-okp n) :in-theory (disable s260-address-row-okp))))
(defthmd s260-address-expressions-at-live-pc
  (implies (and (equal pc (svex-env-lookup "pc" env)) (natp pc) (< pc 104))
    (equal (svexlist-eval (s260-address-rhs) env) (svexlist-eval (s260-address-fields (nth pc (s260-address-table))) env)))
  :hints (("Goal" :use (s260-checked-address-rows (:instance s260-selected-address-row (n 104)) s260-sampled-pc-agrees-with-itself
              (:instance s260-identical-register-words-denote (xs (s260-specialize-expressions (s260-address-rhs) (list (cons "pc" pc))))
                         (ys (s260-address-fields (nth pc (s260-address-table))))))
          :in-theory (union-theories '(s260-address-row-okp s260-specialized-expressions-denote (:e nfix)) (theory 'minimal-theory)))))

; The released source proof checks one FGL event per instruction site.
; Induct through the finite PC domain to expose one reusable statement.
(defun s260-address-cover-event (n)
  (let* ((pc (1- n)) (ref (acl2::packn-pos (list 's14-addresses-pc- pc) 's14-compile-addresses))
         (this (acl2::packn-pos (list 's260-checked-addresses-below- n) 's14-compile-addresses))
         (prev (acl2::packn-pos (list 's260-checked-addresses-below- pc) 's14-compile-addresses)))
    `(local (defthm ,this
       (implies (and (natp pc) (< pc ,n) (s14-in-address-domain pc i j k ell pos token arg0))
                (s14-instruction-addresses-ok pc i j k ell pos token arg0))
       :hints (("Goal" :cases ((equal pc ,pc)) :use (,ref ,@(if (zp pc) nil (list prev)))
                :in-theory (e/d (natp) (s14-in-address-domain s14-instruction-addresses-ok)))) :rule-classes nil))))
(defun s260-address-cover-events (n)
  (if (zp n) nil (cons (s260-address-cover-event n) (s260-address-cover-events (1- n)))))
(make-event (cons 'progn (reverse (s260-address-cover-events 104))))
(defthm s260-source-address-table-refines-every-reference-read-and-write-address
  (implies (and (natp pc) (< pc 104) (s14-in-address-domain pc i j k ell pos token arg0))
           (s14-instruction-addresses-ok pc i j k ell pos token arg0))
  :hints (("Goal" :use (s260-checked-addresses-below-104) :in-theory (theory 'minimal-theory))) :rule-classes nil)

(defund s260-w10-address-comparison ()
   (s260-single-port-comparison (car (s260-address-output-paths)) (s260-address-input-paths) *s260-address-variables*
                             (car (s260-address-rhs)) (s260-instrumented-ports) '(("clk" . 0))))
(local (value-triple (acl2::tshell-ensure)))
(make-event (b* ((pair (s260-w10-address-comparison))) (s260-lrat-equality-event '*s260-w10-address-lrat* (car pair) (cadr pair))))
(defthmd s260-w10-address-projection-checked
   (s260-single-port-valid (car (s260-address-output-paths)) (s260-address-input-paths) *s260-address-variables*
                           (car (s260-address-rhs)) (s260-instrumented-ports) '(("clk" . 0)) *s260-w10-address-lrat*)
   :hints (("Goal" :in-theory (union-theories '((:e s260-single-port-valid) (:e s260-address-output-paths) (:e s260-address-input-paths)
                  (:e s260-address-rhs) (:e s260-instrumented-ports) (:e car)) (theory 'minimal-theory)))))

(defthmd s260-other-physical-address-pins
  (s260-projected-circuit-okp (cdr (s260-address-output-paths)) (s260-address-input-paths) *s260-address-variables*
                              (cdr (s260-address-rhs)) (s260-instrumented-ports) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-address-output-paths)
                      (:e s260-address-input-paths) (:e s260-address-rhs) (:e s260-instrumented-ports) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-address-pair-nonempty
  (and (consp (s260-address-output-paths)) (consp (s260-address-rhs)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-address-output-paths) (:e s260-address-rhs) (:e consp)) (theory 'minimal-theory)))))
(defund s260-physical-address-env (pre) (pairlis$ *s260-address-variables* (s260-port-values (s260-address-input-paths) pre)))
(defthmd s260-physical-address-pc
  (equal (svex-env-lookup "pc" (s260-physical-address-env pre)) (svex-env-lookup (make-svar :name '("core" . "pc")) pre))
  :hints (("Goal" :in-theory (enable s260-physical-address-env s260-address-input-paths s260-port-values svex-env-lookup))))
(defthmd s260-physical-address-mux
 (let ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (equal (s260-port-values (s260-address-output-paths) pre) (svexlist-eval (s260-address-rhs) (s260-physical-address-env pre))))
 :hints (("Goal" :use (s260-w10-address-projection-checked s260-other-physical-address-pins s260-address-pair-nonempty
              (:instance s260-checked-instrumented-combinational-port (output (car (s260-address-output-paths))) (inputs (s260-address-input-paths)) (locals *s260-address-variables*) (expr (car (s260-address-rhs))) (proof *s260-w10-address-lrat*))
              (:instance s260-instrumented-combinational-ports (outputs (cdr (s260-address-output-paths))) (inputs (s260-address-input-paths))
                         (locals *s260-address-variables*) (exprs (cdr (s260-address-rhs)))))
          :expand ((:free (pre) (s260-port-values (s260-address-output-paths) pre)) (:free (e) (svexlist-eval (s260-address-rhs) e)))
          :in-theory (union-theories '(s260-physical-address-env endp atom) (theory 'minimal-theory)))))
(defthm stories260k-rtl-physical-ram-and-rom-address-buses-implement-the-per-instruction-address-table
 (let* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))) (pc (svex-env-lookup (make-svar :name '("core" . "pc")) pre)))
    (implies (and (natp pc) (< pc 104))
      (equal (s260-port-values (s260-address-output-paths) pre)
             (svexlist-eval (s260-address-fields (nth pc (s260-address-table))) (s260-physical-address-env pre)))))
 :hints (("Goal" :use (s260-physical-address-mux
               (:instance s260-address-expressions-at-live-pc (env (s260-physical-address-env (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                          (pc (svex-env-lookup (make-svar :name '("core" . "pc")) (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
          :in-theory (union-theories '(s260-physical-address-pc) (theory 'minimal-theory)))) :rule-classes nil)
