(in-package "SV")
(include-book "routed-kv-state-forms" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd m5d-kv-assoc-append
 (equal (hons-assoc-equal v (append x y)) (or (hons-assoc-equal v x) (hons-assoc-equal v y)))
 :hints (("Goal" :induct (append x y)))))
(defun m5d-kv-zero-delay-keys (table)
 (if (endp table) t (and (equal (svar->delay (caar table)) 0) (m5d-kv-zero-delay-keys (cdr table)))))
(local (defthmd m5d-kv-no-delayed-params
 (implies (and (m5d-kv-zero-delay-keys table) (equal (svar->delay var) 1))
          (not (hons-assoc-equal var table)))
 :hints (("Goal" :induct (m5d-kv-zero-delay-keys table) :in-theory (enable hons-assoc-equal)))))
(local (defthmd m5d-kv-input-register-lookup
 (implies (and (svar-p key) (not (equal key "service_rst_n")) (not (equal key "uart_rx_d"))
               (not (hons-assoc-equal key params)))
  (equal (svex-env-lookup key (s14-public-base-env 1 rx params prior)) (svex-env-lookup key prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-public-base-env svex-env-lookup m5d-kv-assoc-append
  hons-get hons-assoc-equal hons-equal svar-fix-when-svar-p car-cons cdr-cons) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-kv-register-key-is-delayed
 (and (svar-p (s14-public-register-key name)) (equal (svar->delay (s14-public-register-key name)) 1)
      (not (equal (s14-public-register-key name) "service_rst_n")) (not (equal (s14-public-register-key name) "uart_rx_d")))
 :hints (("Goal" :in-theory (enable s14-public-register-key)))))
(defthmd m5d-kv-raw-previous-state-is-the-actual-delayed-register
 (equal (svex-env-lookup (s14-public-register-key name) (s14-public-native-base 1 rx prior))
        (svex-env-lookup (s14-public-register-key name) prior))
 :hints (("Goal" :use ((:instance m5d-kv-input-register-lookup (key (s14-public-register-key name))
          (params (cadddr (s14-machine-tables)))))
   :in-theory (union-theories '(s14-public-native-base m5d-kv-no-delayed-params m5d-kv-register-key-is-delayed
       (:e m5d-kv-zero-delay-keys) (:e s14-machine-tables) (:e car) (:e cdr))
         (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-kv-bus-step-meaning
 (equal (svex-eval (m5d-kv-bus-step we wa old di) env)
    (4vec-concat 16384 (4vec-?* (svex-eval we env)
      (4vec-part-install (svex-eval wa env) 1 (svex-eval old env) (svex-eval di env)) (svex-eval old env)) 0))
 :hints (("Goal" :in-theory (enable m5d-kv-bus-step s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-kv-variable-meaning
 (equal (svex-eval (svex-var v) env) (svex-env-lookup v env)) :hints (("Goal" :in-theory (enable svex-eval)))))
(defun m5d-kv-raw-register (v bank plane physical)
 (svex-env-lookup (s14-public-register-key (m5d-kv-s14-path v bank plane "ram_MEM")) physical))
(defun m5d-kv-fitted-address (v prior rx)
 (svex-eval (m5d-kv-captured-address v) (s14-public-native-base 1 rx prior)))
(defun m5d-kv-probe-bit (name prior rx)
 (svex-eval (m5d-kv-pre-pin name) (s14-public-native-base 1 rx prior)))
(defthmd m5d-every-routed-kv-plane-is-its-physical-write-port-transition
 (b* ((before (m5d-kv-raw-register v bank plane prior))
      (we (m5d-kv-probe-bit (m5d-kv-contact-enable v bank) prior rx))
      (wa (m5d-kv-fitted-address v prior rx))
      (di (m5d-kv-probe-bit (m5d-kv-contact-bit "result" plane) prior rx)))
  (implies (and (bitp rx) (booleanp v) (bitp bank) (natp plane) (< plane 16))
   (equal (m5d-kv-raw-register v bank plane (s14-public-native-high prior 1 rx))
       (4vec-concat 16384 (4vec-?* we (4vec-part-install wa 1 before di) before) 0))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (rst 1)
                        (name (m5d-kv-s14-path v bank plane "ram_MEM")))
    (:instance m5d-all-64-native-ram-updates-have-the-original-write-and-data-contacts (b bank) (p plane))
    (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
        (term (s14-public-register-form (m5d-kv-s14-path v bank plane "ram_MEM")))))
   :in-theory (union-theories '(m5d-kv-raw-register m5d-kv-ram-term m5d-kv-named-step m5d-kv-bus-step-meaning
              m5d-kv-reg-word m5d-kv-probe-bit m5d-kv-fitted-address m5d-kv-variable-meaning
              m5d-kv-raw-previous-state-is-the-actual-delayed-register (:e bitp)) (theory 'minimal-theory))
    :do-not-induct t)))

