; Four-valued physical read, write, and hold on all 388 scalar storage
; lanes and 388 fetched lanes. Simultaneous fetch/write sees the true pre-edge
; stored word. The recursive theorem applies from an arbitrary native state.
(in-package "SV")

(include-book "native-winner-selection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (value-triple (acl2::tshell-ensure)))

(local
 (defthmd s14-winner-if-different-meaning
 (equal (svex-eval (s14-winner-if-different control value sample wanted) env)
       (if (and (equal (svex-eval control env) (svex-eval value env))
                (not (equal (svex-eval sample env) (svex-eval wanted env)))) 1 0))
 :hints (("Goal" :in-theory (enable s14-winner-if-different s14-public-limit-term
            svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-bitnot 4vec-bitand 4vec-concat bool->vec)))))

(local (defthm s14-winner-empty-mask-is-unrestricted (svex-env-boolmasks-ok env nil) :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))

(local
 (defthmd s14-winner-low-projections-are-native-half-clock
  (equal (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
     (svex-eval (s14-winner-prerise-pin-term name) (s14-public-native-base rst rx prior)))
  :hints (("Goal" :cases ((svex-lookup name (cadr (s14-machine-tables))))
    :in-theory (union-theories '(s14-native-half-clock s14-public-native-base s14-public-base-env
         s14-winner-prerise-pin-term svex-env-lookup-of-svex-alist-eval
         svex-rewrite-top-correct svex-eval-of-svex-compose svex-alist-eval
         svex-eval-of-quoted (:e svex-quote) (:e svex-kind) (:e svex-quote->val)
         (:e svar-p) (:e svex-alist-eval) (:e svex-eval) binary-append
         car-cons cdr-cons mv-nth (:e mv-nth) (:e zp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-winner-bus-projection-is-the-physical-d-port
  (equal (s14-winner-sampled-bus pins (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
         (svex-eval (s14-winner-prerise-bits-term pins) (s14-public-native-base rst rx prior)))
  :hints (("Goal" :induct (len pins)
    :in-theory (e/d (s14-winner-sampled-bus s14-winner-prerise-bits-term
            s14-winner-low-projections-are-native-half-clock svex-eval svexlist-eval svex-apply)
      (4vec-concat s14-native-half-clock s14-public-native-base s14-winner-prerise-pin-term svex-env-lookup))))))

(local
 (defthmd s14-winner-old-register-ignores-input-pins
   (implies (and (not (equal (svar-fix key) "service_rst_n"))
                 (not (equal (svar-fix key) "uart_rx_d")))
     (equal (svex-env-lookup key (list* (cons "service_rst_n" rst) (cons "uart_rx_d" rx) tail))
            (svex-env-lookup key tail)))
   :hints (("Goal" :in-theory (enable svex-env-lookup) :do-not-induct t))))

(defconst *s14-physical-scalar-registers*
 '((:token "token_q" "token_operand") (:ss "ss_q" "ss_operand") (:den "den_q" "den_operand")
   (:a "a_q" "a_operand") (:b "b_q" "b_operand") (:c "c_q" "c_operand")
   (:e "e_q" "e_operand") (:best "best_q" "best_operand") (:winner "winner_q" "winner_operand")))

(defun s14-scalar-native-lane (bank) (assoc-eq bank (s14-native-strobe-catalog)))

(defun s14-scalar-register-term (name width risen)
 (let ((field (list nil name width)))
  (if risen (s14-public-risen-term field) (s14-public-previous-term field))))

(defun s14-scalar-full-field (bank fetched risen)
 (let* ((reg (assoc-eq bank *s14-physical-scalar-registers*)) (row (s14-scalar-native-lane bank))
        (width (len (nth 6 row)))
        (term (s14-scalar-register-term (cons "core" (if fetched (caddr reg) (cadr reg))) width risen)))
  (if (and (eq bank :winner) (not fetched))
     (svex-call 'concat (list 9 (s14-scalar-register-term "winner" 9 risen) (s14-scalar-register-term '("core" . "winner_q") 1 risen))) term)))

(defun s14-scalar-en-term (bank fetched)
 (s14-winner-prerise-pin-term (nth (if fetched 2 3) (s14-scalar-native-lane bank))))

(defun s14-scalar-write-d-term (bank)
 (s14-winner-prerise-bits-term (nth 7 (s14-scalar-native-lane bank))))

(defun s14-scalar-dff-test (bank fetched v)
 (let* ((ctl (s14-scalar-en-term bank fetched)) (actual (s14-scalar-full-field bank fetched t))
        (want (cond ((equal v 0) (s14-scalar-full-field bank fetched nil))
                    (fetched (s14-scalar-full-field bank nil nil))
                    (t (s14-scalar-write-d-term bank)))))
 (svex-rewrite-top (s14-winner-if-different ctl v actual want))))

(defun s14-scalar-desired (bank readp value)
 (cond ((eql value 0) (s14-scalar-full-field bank readp nil))
       (readp (s14-scalar-full-field bank nil nil)) (t (s14-scalar-write-d-term bank))))

(defun s14-scalar-defined-case (bank readp value env)
 (implies (equal (svex-eval (s14-scalar-en-term bank readp) env) value)
    (equal (svex-eval (s14-scalar-full-field bank readp t) env) (svex-eval (s14-scalar-desired bank readp value) env))))

(local (defthmd s14-scalar-checked-equation-for-known-enable
 (implies (and (bitp v) (s14-snapshot-verified-proof (s14-scalar-dff-test bank readp v) nil proof))
          (s14-scalar-defined-case bank readp v env))
 :hints (("Goal" :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
       (term (s14-scalar-dff-test bank readp v)) (bools nil))
       (:instance s14-winner-if-different-meaning (control (s14-scalar-en-term bank readp)) (value v)
           (sample (s14-scalar-full-field bank readp t)) (wanted (s14-scalar-desired bank readp v))))
    :in-theory (union-theories '(s14-scalar-defined-case s14-scalar-dff-test s14-scalar-desired
       svex-rewrite-top-correct s14-winner-empty-mask-is-unrestricted (:e svar-boolmasks-p) (:e equal)
       bitp svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-scalar-one-case-name (k f v)
 (acl2::packn-pos (list 's14-physical-cell- k (if f '-read- '-write-) v) 's14-scalar-one-case-name))

(defun s14-scalar-prove-one (k f v)
 (declare (xargs :mode :program))
 (let ((p (s14-snapshot-checked-region-certificate (s14-scalar-dff-test k f v) nil)))
  `(local (defthm ,(s14-scalar-one-case-name k f v) (s14-scalar-defined-case ,k ,f ,v env)
    :hints (("Goal" :use ((:instance s14-scalar-checked-equation-for-known-enable (bank ,k) (readp ,f) (v ,v) (proof ',p)))
      :in-theory (union-theories '((:e s14-scalar-dff-test) (:e s14-snapshot-verified-proof) (:e bitp))
        (theory 'minimal-theory))))))))

(defun s14-scalar-prove-row (k)
 (declare (xargs :mode :program))
 (list (s14-scalar-prove-one k nil 0) (s14-scalar-prove-one k nil 1)
       (s14-scalar-prove-one k t 0) (s14-scalar-prove-one k t 1)
   `(local (defthm ,(acl2::packn-pos (list 's14-both-word-ports- k) 's14-scalar-prove-row)
      (implies (and (booleanp readp) (bitp v)) (s14-scalar-defined-case ,k readp v env))
      :hints (("Goal" :cases ((equal v 0) (equal readp t))
          :in-theory (union-theories '(bitp booleanp ,(s14-scalar-one-case-name k t 0) ,(s14-scalar-one-case-name k t 1)
                 ,(s14-scalar-one-case-name k nil 0) ,(s14-scalar-one-case-name k nil 1)) (theory 'minimal-theory))))))))

(defun s14-scalar-prove-rows (rows)
 (declare (xargs :mode :program))
 (if (endp rows) nil (append (s14-scalar-prove-row (caar rows)) (s14-scalar-prove-rows (cdr rows)))))

(make-event (value (cons 'progn (s14-scalar-prove-rows *s14-physical-scalar-registers*))))

(defthmd s14-all-ordinary-scalar-flops-sample-their-actual-storage-or-result-bus
 (implies (and (assoc-equal bank *s14-physical-scalar-registers*) (booleanp readp) (bitp v))
          (s14-scalar-defined-case bank readp v env))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal
     s14-both-word-ports-token s14-both-word-ports-ss s14-both-word-ports-den s14-both-word-ports-a s14-both-word-ports-b
     s14-both-word-ports-c s14-both-word-ports-e s14-both-word-ports-best s14-both-word-ports-winner
     (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scalar-native-part (name width machine)
 (4vec-concat width (svex-env-lookup (s14-public-register-key name) machine) 0))

(defun s14-scalar-actual-word (bank readp machine)
 (let* ((reg (assoc-eq bank *s14-physical-scalar-registers*)) (width (len (nth 6 (s14-scalar-native-lane bank))))
        (name (cons "core" (if readp (caddr reg) (cadr reg)))))
  (if (and (eq bank :winner) (not readp))
    (4vec-concat 9 (s14-scalar-native-part "winner" 9 machine)
                       (s14-scalar-native-part '("core" . "winner_q") 1 machine))
    (s14-scalar-native-part name width machine))))

(local (defthmd s14-scalar-limit-term-eval
 (implies (natp width)
   (equal (svex-eval (s14-public-limit-term width expr) env) (4vec-concat width (svex-eval expr env) 0)))
 :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply
           svex-kind svex-quote->val svex-fix)
        (4vec-concat))))))

(local (defthmd s14-scalar-numeric-register-key-eval
 (equal (svex-eval (svex-var (s14-public-register-key name)) env) (svex-env-lookup (s14-public-register-key name) env))
 :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd s14-scalar-register-term-is-the-selected-register
 (implies (and (natp width) (bitp rst) (bitp rx))
   (equal (svex-eval (s14-scalar-register-term name width risen) (s14-public-native-base rst rx prior))
      (s14-scalar-native-part name width (if risen (s14-public-native-high prior rst rx) (s14-public-native-base rst rx prior)))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge))
   :in-theory (union-theories '(s14-scalar-register-term s14-public-risen-term s14-public-previous-term s14-scalar-native-part
      s14-scalar-limit-term-eval s14-scalar-numeric-register-key-eval car-cons cdr-cons)
      (theory 'minimal-theory))))))

(local (defthmd s14-scalar-packing-two-physical-registers
 (equal (svex-eval (svex-call 'concat (list 9 a b)) env) (4vec-concat 9 (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-concat))))))

(local (defthmd s14-scalar-field-uses-the-actual-registers
 (implies (and (bitp rst) (bitp rx))
   (equal (svex-eval (s14-scalar-full-field bank readp risen) (s14-public-native-base rst rx prior))
          (s14-scalar-actual-word bank readp (if risen (s14-public-native-high prior rst rx) (s14-public-native-base rst rx prior)))))
 :hints (("Goal" :in-theory (union-theories '(s14-scalar-actual-word s14-scalar-full-field
     s14-scalar-packing-two-physical-registers s14-scalar-register-term-is-the-selected-register
     (:type-prescription len) natp (:e natp) (:e equal)) (theory 'minimal-theory))))))

(defun s14-scalar-nonshadowed-reg (name)
 (and (not (equal (svar-fix (s14-public-register-key name)) "service_rst_n"))
      (not (equal (svar-fix (s14-public-register-key name)) "uart_rx_d"))
      (not (svex-env-boundp (s14-public-register-key name) (cadddr (s14-machine-tables))))))

(local (defthmd s14-scalar-one-native-register-through-env
 (implies (s14-scalar-nonshadowed-reg name)
   (equal (s14-scalar-native-part name width (s14-public-native-base rst rx prior))
          (s14-scalar-native-part name width prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-scalar-nonshadowed-reg s14-scalar-native-part 
       s14-public-native-base s14-public-base-env s14-winner-old-register-ignores-input-pins svex-env-lookup-of-append)
    (theory 'minimal-theory))))))

(local (defthmd s14-scalar-declared-registers-are-in-the-original-machine
 (implies (assoc-eq bank *s14-physical-scalar-registers*)
   (and (s14-scalar-nonshadowed-reg (cons "core" (cadr (assoc-eq bank *s14-physical-scalar-registers*))))
        (s14-scalar-nonshadowed-reg (cons "core" (caddr (assoc-eq bank *s14-physical-scalar-registers*))))
        (s14-scalar-nonshadowed-reg "winner") (s14-scalar-nonshadowed-reg '("core" . "winner_q"))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e consp) (:e equal) (:e cons)
                 (:e s14-scalar-nonshadowed-reg)) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scalar-native-prior-word-from-real-machine
 (implies (assoc-eq bank *s14-physical-scalar-registers*)
   (equal (s14-scalar-actual-word bank readp (s14-public-native-base rst rx prior))
          (s14-scalar-actual-word bank readp prior)))
 :hints (("Goal" :use (s14-scalar-declared-registers-are-in-the-original-machine)
   :in-theory (union-theories '(s14-scalar-actual-word s14-scalar-one-native-register-through-env
        (:e s14-scalar-nonshadowed-reg) (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-all-nine-scalar-stores-and-fetch-latches-on-the-real-rising-edge
 (let* ((row (s14-scalar-native-lane bank)) (sample (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
        (v (svex-env-lookup (nth (if readp 2 3) row) sample)))
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (booleanp readp) (bitp rst) (bitp rx) (bitp v))
   (equal (s14-scalar-actual-word bank readp (s14-public-native-high prior rst rx))
          (cond ((eql v 0) (s14-scalar-actual-word bank readp prior))
                (readp (s14-scalar-actual-word bank nil prior))
                (t (s14-winner-sampled-bus (nth 7 row) sample))))))
 :hints (("Goal" :use ((:instance s14-all-ordinary-scalar-flops-sample-their-actual-storage-or-result-bus
        (env (s14-public-native-base rst rx prior))
        (v (svex-env-lookup (nth (if readp 2 3) (s14-scalar-native-lane bank))
               (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))))
    :in-theory (union-theories '(s14-scalar-defined-case s14-scalar-desired s14-scalar-en-term s14-scalar-write-d-term
        s14-scalar-field-uses-the-actual-registers s14-scalar-native-prior-word-from-real-machine
        s14-winner-low-projections-are-native-half-clock s14-winner-bus-projection-is-the-physical-d-port)
      (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scalar-observed-storage (bank prior)
 (list (s14-scalar-actual-word bank nil prior) (s14-scalar-actual-word bank t prior)))

(defun s14-scalar-clock-word (bank prior rst rx)
 (b* (((mv & pre) (s14-native-half-clock prior 0 rst rx nil)) (row (s14-scalar-native-lane bank)))
   (list (svex-env-lookup (nth 2 row) pre) (svex-env-lookup (nth 3 row) pre)
         (s14-winner-sampled-bus (nth 7 row) pre))))

(defun s14-scalar-store-step (s event)
 (list (if (eql (cadr event) 1) (caddr event) (car s))
       (if (eql (car event) 1) (car s) (cadr s))))

(defthmd s14-both-scalar-ports-advance-together-from-the-prior-registers
 (let ((s (s14-scalar-observed-storage bank prior)) (event (s14-scalar-clock-word bank prior rst rx)))
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rst) (bitp rx)
                (bitp (car event)) (bitp (cadr event)))
    (equal (s14-scalar-observed-storage bank (s14-public-native-high prior rst rx)) (s14-scalar-store-step s event))))
 :hints (("Goal" :use ((:instance s14-all-nine-scalar-stores-and-fetch-latches-on-the-real-rising-edge (readp t))
                        (:instance s14-all-nine-scalar-stores-and-fetch-latches-on-the-real-rising-edge (readp nil)))
   :in-theory (union-theories '(s14-scalar-observed-storage s14-scalar-clock-word s14-scalar-store-step
         bitp (:e bitp) (:e booleanp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scalar-effects-in-native-run (bank prior pins)
 (if (endp pins) nil
   (let* ((rst (caar pins)) (rx (cadar pins)) (ev (s14-scalar-clock-word bank prior rst rx)))
    (cons (list* rst rx ev)
      (s14-scalar-effects-in-native-run bank (s14-public-native-high prior rst rx) (cdr pins))))))

(defun s14-scalar-binary-commands (trace)
 (if (endp trace) t
   (and (bitp (nth 0 (car trace))) (bitp (nth 1 (car trace))) (bitp (nth 2 (car trace))) (bitp (nth 3 (car trace)))
        (s14-scalar-binary-commands (cdr trace)))))

(defun s14-scalar-execute (s trace)
 (if (endp trace) s (s14-scalar-execute (s14-scalar-store-step s (cddar trace)) (cdr trace))))

(local (defthm s14-scalar-event-has-a-write-command (and (consp (s14-scalar-clock-word bank prior rst rx))
 (equal (nth 1 (s14-scalar-clock-word bank prior rst rx)) (cadr (s14-scalar-clock-word bank prior rst rx))))
 :hints (("Goal" :in-theory (e/d (s14-scalar-clock-word nth) (s14-native-half-clock s14-scalar-native-lane s14-winner-sampled-bus svex-env-lookup))))))

(defthmd s14-every-ordinary-scalar-and-fetched-word-is-the-accumulation-of-actual-past-effects
 (let ((trace (s14-scalar-effects-in-native-run bank prior pins)))
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (s14-scalar-binary-commands trace))
   (equal (s14-scalar-observed-storage bank (s14-winner-drive prior pins))
          (s14-scalar-execute (s14-scalar-observed-storage bank prior) trace))))
 :hints (("Goal" :induct (s14-scalar-effects-in-native-run bank prior pins)
   :in-theory (union-theories '(s14-scalar-effects-in-native-run s14-scalar-binary-commands s14-scalar-execute
        s14-winner-drive s14-both-scalar-ports-advance-together-from-the-prior-registers
        s14-scalar-event-has-a-write-command nth car-cons cdr-cons (:e zp) (:e bitp) (:e binary-+) (:e nth) (:e equal) endp)
      (theory 'minimal-theory)))))
