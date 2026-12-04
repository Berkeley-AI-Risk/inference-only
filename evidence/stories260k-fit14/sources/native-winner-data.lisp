; The winner is a nine-bit physical register shared by service and core.
(in-package "SV")
(include-book "native-public-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "snapshot-region-logic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(defconst *s14-winner-data-contact-names*
 '("chip/service/core/result[0]" "chip/service/core/result[1]" "chip/service/core/result[2]"
   "chip/service/core/result[3]" "chip/service/core/result[4]" "chip/service/core/result[5]"
   "chip/service/core/result[6]" "chip/service/core/result[7]" "chip/service/core/result[8]"))
(defconst *s14-winner-clock-enable-name* "chip/service/core/winner_q_9_10")
(defun s14-winner-prerise-pin-term (name)
 (let ((expr (svex-lookup name (cadr (s14-machine-tables)))))
  (svex-rewrite-top (svex-compose (or expr (svex-quote (4vec-x))) '(("core_clk" . 0))))))
(defun s14-winner-prerise-bits-term (names)
 (if (endp names) 0 (svex-call 'concat (list 1 (s14-winner-prerise-pin-term (car names)) (s14-winner-prerise-bits-term (cdr names))))))
(defun s14-winner-choice-obligation (value)
 (let* ((ce (s14-winner-prerise-pin-term *s14-winner-clock-enable-name*))
        (actual (s14-public-register-form "winner"))
        (expected (if (eql value 1) (s14-winner-prerise-bits-term *s14-winner-data-contact-names*)
                    (s14-public-previous-term '("winner" "winner" 9)))))
  (svex-rewrite-top (s14-public-limit-term 1
    (svex-call 'bitand (list (svex-call '=== (list ce value)) (svex-call 'bitnot (list (svex-call '=== (list actual expected))))))))))
(defun s14-winner-if-different (control value sample wanted)
 (s14-public-limit-term 1
   (svex-call 'bitand (list (svex-call '=== (list control value))
       (svex-call 'bitnot (list (svex-call '=== (list sample wanted))))))))
(local
 (defthmd s14-winner-if-different-meaning
 (equal (svex-eval (s14-winner-if-different control value sample wanted) env)
       (if (and (equal (svex-eval control env) (svex-eval value env))
                (not (equal (svex-eval sample env) (svex-eval wanted env)))) 1 0))
 :hints (("Goal" :in-theory (enable s14-winner-if-different s14-public-limit-term
            svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-bitnot 4vec-bitand 4vec-concat bool->vec)))))
(local
 (defthmd s14-winner-choice-obligation-means-equality
  (implies (and (bitp value)
       (equal (svex-eval (s14-winner-prerise-pin-term *s14-winner-clock-enable-name*) env) value)
       (equal (svex-eval (s14-winner-choice-obligation value) env) 0))
     (equal (svex-eval (s14-public-register-form "winner") env)
            (if (eql value 1) (svex-eval (s14-winner-prerise-bits-term *s14-winner-data-contact-names*) env)
                (svex-eval (s14-public-previous-term '("winner" "winner" 9)) env))))
  :hints (("Goal" :cases ((equal value 1))
   :use ((:instance s14-winner-if-different-meaning
     (control (s14-winner-prerise-pin-term *s14-winner-clock-enable-name*))
     (sample (s14-public-register-form "winner"))
     (wanted (if (eql value 1) (s14-winner-prerise-bits-term *s14-winner-data-contact-names*)
           (s14-public-previous-term '("winner" "winner" 9))))))
   :in-theory (union-theories '(s14-winner-choice-obligation s14-winner-if-different svex-rewrite-top-correct
          bitp (:e svex-eval) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal))
       (theory 'minimal-theory)) :do-not-induct t))))
(local (defthm s14-winner-empty-mask-is-unrestricted (svex-env-boolmasks-ok env nil) :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))
(defun s14-winner-generate-data-choice (v)
 (declare (xargs :mode :program))
 (let* ((term (s14-winner-choice-obligation v)) (proof (s14-snapshot-checked-region-certificate term nil))
        (name (if (eql v 1) 's14-native-winner-data-selected 's14-native-winner-data-held)))
   `(defthmd ,name
       (implies (equal (svex-eval (s14-winner-prerise-pin-term *s14-winner-clock-enable-name*) env) ,v)
          (equal (svex-eval (s14-public-register-form "winner") env)
                 (svex-eval ,(if (eql v 1) '(s14-winner-prerise-bits-term *s14-winner-data-contact-names*)
                '(s14-public-previous-term '("winner" "winner" 9))) env)))
       :hints (("Goal" :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
          (term (s14-winner-choice-obligation ,v)) (bools nil) (proof ',proof))
         (:instance s14-winner-choice-obligation-means-equality (value ,v)))
         :in-theory (union-theories '((:e s14-winner-choice-obligation) (:e s14-snapshot-verified-proof)
               (:e svar-boolmasks-p) s14-winner-empty-mask-is-unrestricted (:e bitp) (:e equal))
             (theory 'minimal-theory)) :do-not-induct t)))))
(make-event (value (s14-winner-generate-data-choice 0)))
(make-event (value (s14-winner-generate-data-choice 1)))
(defun s14-winner-sampled-bus (pins snapshot)
 (if (endp pins) 0 (4vec-concat 1 (svex-env-lookup (car pins) snapshot)
                         (s14-winner-sampled-bus (cdr pins) snapshot))))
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
(local (defthmd s14-winner-low-old-term-evaluates
  (equal (svex-eval (s14-public-previous-term '("winner" "winner" 9)) env)
         (4vec-concat 9 (svex-env-lookup (s14-public-register-key "winner") env) 0))
  :hints (("Goal" :in-theory (e/d ((:e s14-public-previous-term) (:e s14-public-register-key)
                  svex-eval svexlist-eval svex-apply) (svex-env-lookup 4vec-concat)) :do-not-induct t))))
(local (defthmd s14-winner-low-previous-is-the-prior
  (equal (svex-eval (s14-public-previous-term '("winner" "winner" 9))
                     (s14-public-native-base rst rx prior))
         (4vec-concat 9 (svex-env-lookup (s14-public-register-key "winner") prior) 0))
  :hints (("Goal" :in-theory (union-theories
   '(s14-winner-low-old-term-evaluates s14-public-native-base s14-public-base-env
      s14-winner-old-register-ignores-input-pins svex-env-lookup-of-append
      (:e s14-public-register-key) (:e svar-fix) (:e s14-machine-tables)
      (:e svar-p) (:e equal) (:e svex-env-boundp) (:e car) (:e cdr) car-cons cdr-cons)
   (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-winner-rising-edge-captures-nine-actual-result-pins-or-retains-the-prior
 (let* ((sample (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
        (ce (svex-env-lookup *s14-winner-clock-enable-name* sample)))
  (implies (and (bitp rst) (bitp rx) (bitp ce))
   (equal (svex-env-lookup (s14-public-register-key "winner") (s14-public-native-high prior rst rx))
        (if (eql ce 1) (s14-winner-sampled-bus *s14-winner-data-contact-names* sample)
            (4vec-concat 9 (svex-env-lookup (s14-public-register-key "winner") prior) 0)))))
 :hints (("Goal" :cases ((equal (svex-env-lookup *s14-winner-clock-enable-name*
                          (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))) 1))
   :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name "winner"))
     (:instance s14-winner-low-projections-are-native-half-clock (name *s14-winner-clock-enable-name*))
     (:instance s14-winner-bus-projection-is-the-physical-d-port (pins *s14-winner-data-contact-names*))
     (:instance s14-native-winner-data-selected (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-winner-data-held (env (s14-public-native-base rst rx prior)))
     s14-winner-low-previous-is-the-prior)
   :in-theory (union-theories '(bitp (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))
