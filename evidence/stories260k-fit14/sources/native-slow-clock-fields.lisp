(in-package "SV")
(include-book "native-slow-clock-arguments" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-slow-field-lookup-of-a-pin
  (equal (svex-env-lookup key (cons (cons pin val) rest))
         (if (equal (svar-fix key) pin) (4vec-fix val)
             (svex-env-lookup key rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-actual-delay-key-in-base-has-the-prior-register-value
  (implies (and (svar-p key) (not (equal key "service_rst_n")) (not (equal key "uart_rx_d"))
                (not (svex-env-boundp key params)))
     (equal (svex-env-lookup key (s14-public-base-env rst rx params prior))
            (svex-env-lookup key prior)))
  :hints (("Goal" :in-theory (enable s14-public-base-env s14-slow-field-lookup-of-a-pin svex-env-lookup-of-append)))))

(local
 (defthmd s14-iterative-sample-limits-a-previous-register-to-its-word-width
   (implies (member-equal (caddr row) '(1 5 6))
     (equal (svex-eval (s14-public-previous-term row) env)
            (4vec-concat (caddr row) (svex-env-lookup (s14-public-register-key (cadr row)) env) 0)))
   :hints (("Goal" :in-theory
                (enable s14-public-previous-term s14-public-limit-term
                        svex-eval svexlist-eval svex-apply)))))

(defun s14-actual-iterative-control-rows (rootp)
 (list (car (s14-slow-projected-control-rows rootp :busy))
       (car (s14-slow-projected-control-rows rootp :valid))
       (car (s14-slow-projected-control-rows rootp :iteration))))

(defun s14-iterative-delay-keys-avoid-static-and-pin-bindings (rows)
 (if (endp rows) t
   (let ((key (s14-public-register-key (cadar rows))))
     (and (svar-p key) (not (equal key "service_rst_n")) (not (equal key "uart_rx_d"))
          (not (svex-env-boundp key (cadddr (s14-machine-tables))))
          (member-equal (caddar rows) '(1 5 6))
          (s14-iterative-delay-keys-avoid-static-and-pin-bindings (cdr rows))))))

(local
 (defthmd s14-iterative-fields-read-the-same-registers-with-the-public-pins-present
   (implies (s14-iterative-delay-keys-avoid-static-and-pin-bindings rows)
       (equal (s14-public-read-fields rows (s14-public-native-base rst rx prior))
              (s14-public-read-fields rows prior)))
   :hints (("Goal" :induct (s14-iterative-delay-keys-avoid-static-and-pin-bindings rows)
     :in-theory (e/d (s14-iterative-delay-keys-avoid-static-and-pin-bindings
                      s14-public-read-fields s14-public-native-base
                      s14-actual-delay-key-in-base-has-the-prior-register-value
                      s14-iterative-sample-limits-a-previous-register-to-its-word-width)
                  (s14-machine-tables (:e s14-machine-tables) s14-public-previous-term
                   s14-public-base-env s14-public-register-key))))))

(defthmd s14-iterative-argument-view-is-the-actual-prior-busy-valid-and-count
 (implies (booleanp rootp)
    (equal (s14-fitted-slow-control-view rootp (s14-public-native-base rst rx prior))
           (s14-fitted-slow-control-view rootp prior)))
 :hints (("Goal"
   :use ((:instance s14-iterative-fields-read-the-same-registers-with-the-public-pins-present
                 (rows (s14-actual-iterative-control-rows rootp)))) 
   :in-theory (union-theories '(booleanp s14-actual-iterative-control-rows
                 s14-fitted-slow-control-view s14-public-read-fields car-cons cdr-cons
                 (:e s14-actual-iterative-control-rows) (:e s14-slow-projected-control-rows)
                 (:e s14-iterative-delay-keys-avoid-static-and-pin-bindings) (:e endp) (:e car) (:e cdr))
                (theory 'minimal-theory))
   :cases ((equal rootp nil)) :do-not '(preprocess) :do-not-induct t)))
