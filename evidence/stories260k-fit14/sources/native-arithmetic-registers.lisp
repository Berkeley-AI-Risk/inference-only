(in-package "SV")
(include-book "native-arithmetic-sources" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-arithmetic-prior-known-terms (fields)
  (if (endp fields) nil
    (cons (s14-arithmetic-known-word (s14-public-previous-term (car fields)))
          (s14-arithmetic-prior-known-terms (cdr fields)))))

(defun s14-arithmetic-register-difference (fields)
  (if (endp fields) 0
    (s14-arithmetic-select
      (s14-public-bit-difference (s14-public-risen-term (caar fields)) (cdar fields))
      1 (s14-arithmetic-register-difference (cdr fields)))))

(defthmd s14-arithmetic-no-difference-names-every-physical-field
  (implies (and (assoc-equal field fields)
                (equal (svex-eval (s14-arithmetic-register-difference fields) env) 0))
    (equal (svex-eval (s14-public-risen-term field) env)
           (svex-eval (cdr (assoc-equal field fields)) env)))
  :hints (("Goal" :induct (s14-arithmetic-register-difference fields)
    :in-theory (union-theories '(s14-arithmetic-register-difference
        s14-arithmetic-eval-case-select s14-public-bit-difference-means-unequal
        svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) assoc-equal bitp)
      (theory 'minimal-theory)))))

(local (defthmd s14-arithmetic-evaluated-register-width
  (implies (natp width)
    (equal (svex-eval (s14-public-limit-term width term) env)
           (4vec-concat width (svex-eval term env) 0)))
  :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval
                                     svex-apply svex-kind svex-quote->val)))))

(defthmd s14-arithmetic-evaluated-risen-word-is-the-real-delayed-field
  (implies (and (bitp rx) (natp (caddr field)))
    (equal (svex-eval (s14-public-risen-term field) (s14-public-native-base 1 rx prior))
           (4vec-concat (caddr field)
             (svex-env-lookup (s14-public-register-key (cadr field)) (s14-public-native-high prior 1 rx))
             0)))
  :hints (("Goal"
    :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name (cadr field)) (rst 1)))
    :in-theory (union-theories '(s14-public-risen-term s14-arithmetic-evaluated-register-width (:e bitp))
                   (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd s14-arithmetic-delay-variable-evaluation
  (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
  :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd s14-arithmetic-lookup-through-a-bound-pin
  (equal (svex-env-lookup key (cons (cons pin value) rest))
         (if (equal (svar-fix key) pin) (4vec-fix value) (svex-env-lookup key rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(defthmd s14-arithmetic-evaluated-delayed-word-is-the-prior-field
  (let ((key (s14-public-register-key (cadr field))) (width (caddr field)))
    (implies (and (natp width)
                  (not (equal (svar-fix key) "service_rst_n"))
                  (not (equal (svar-fix key) "uart_rx_d"))
                  (not (svex-env-boundp key (cadddr (s14-machine-tables)))))
      (equal (svex-eval (s14-public-previous-term field) (s14-public-native-base rst rx prior))
             (4vec-concat width (svex-env-lookup key prior) 0))))
  :hints (("Goal"
    :in-theory (union-theories '(s14-public-previous-term s14-arithmetic-evaluated-register-width
        s14-arithmetic-delay-variable-evaluation s14-public-native-base s14-public-base-env
        s14-arithmetic-lookup-through-a-bound-pin svex-env-lookup-of-append)
      (theory 'minimal-theory)) :do-not-induct t)))
