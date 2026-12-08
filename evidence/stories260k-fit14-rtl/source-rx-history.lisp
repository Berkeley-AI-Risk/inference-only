(in-package "SV")
(include-book "source-register-carry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reset-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s260-rx-input-env (vals pin rst)
  (pairlis$ (s260-serial-local-names :rx) (list* rst pin vals)))
(defund s260-rx-primitive-env (vals pin rst)
  (append (list (cons "clk" 1) (s14-old-pin "clk" 0)
                (cons "rst_n" rst) (s14-old-pin "rst_n" rst) (s14-old-pin "serial_i" pin))
          (s14-field-env *s14-rx-fields* vals)))
(defund s260-rx-substitution ()
  (let ((ports (cons "serial_i" (strip-cars *s14-rx-fields*))))
    (list* '("clk" . 1) (s14-old-pin "clk" 0) '("rst_n" . "rst_n") (s14-old-pin "rst_n" "rst_n")
           (s14-delay-vars (pairlis$ ports (s260-formal-port-vars ports))))))
(defthmd s260-rx-substitution-is-the-receiver
  (equal (s260-serial-equations :rx)
         (svexlist-rewrite-top (svexlist-subst-memo *s14-rx-eqs* (s260-rx-substitution))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-serial-equations) (:e s260-rx-substitution)
             (:e svexlist-rewrite-top-fn) (:e svexlist-subst-memo)) (theory 'minimal-theory)))))
(defthmd s260-rx-port-word-evaluations
  (equal (svex-alist-eval (s260-rx-substitution) (s260-rx-input-env vals pin rst))
         (svex-env-fix (s260-rx-primitive-env vals pin rst)))
  :hints (("Goal" :in-theory (enable s260-rx-input-env s260-rx-primitive-env svex-env-fix
                    svex-alist-eval svex-env-lookup s14-field-env s14-old-pin pairlis$ svex-eval
                    svex-kind svex-var->name svex-quote->val))))
(defthmd s260-rx-group-computes-the-primitive-transition
  (equal (svexlist-eval (s260-serial-equations :rx) (s260-rx-input-env vals pin rst))
         (s14-rx-next vals pin rst))
  :hints (("Goal" :use (s260-rx-substitution-is-the-receiver s260-rx-port-word-evaluations)
           :in-theory (union-theories '(s14-rx-next s260-rx-primitive-env return-last
                    s260-substitution-preserves-shared-terms svexlist-rewrite-top-correct
                    svexlist-eval-of-svexlist-subst svexlist-eval-of-svex-env-fix-env)
                    (theory 'minimal-theory)))))


(defun s260-ports-in-scope-p (paths keys)
  (if (endp paths) t
    (and (member-equal (make-svar :name (car paths)) (svarlist-fix keys))
         (s260-ports-in-scope-p (cdr paths) keys))))
(defthmd s260-extract-agrees-on-measured-paths
  (implies (s260-ports-in-scope-p paths keys)
           (equal (s260-port-values paths (svex-env-extract keys env)) (s260-port-values paths env)))
  :hints (("Goal" :induct (len paths)
           :in-theory (enable s260-ports-in-scope-p s260-port-values))))
(defund s260-rx-paths () (s260-serial-output-paths :rx))
(defund s260-rx-reg-state (prior fixed) (s260-register-view (s260-rx-paths) prior fixed))
(defund s260-rx-after-reset () (car *s14-reset-front*))
(defthmd s260-reset-includes-rx-state
  (and (s260-ports-in-scope-p (s260-rx-paths) (s260-reset-register-keys))
       (equal (s260-port-values (s260-rx-paths) (s260-reset-register-snapshot)) (s260-rx-after-reset))
       (s14-rxp (s260-rx-after-reset))
       (equal (s14-rx-decode (s260-rx-after-reset)) (acl2::tp-rx-reset)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-ports-in-scope-p) (:e s260-rx-paths)
                   (:e s260-reset-register-keys) (:e s260-port-values) (:e s260-reset-register-snapshot)
                   (:e s260-rx-after-reset) (:e s14-rxp) (:e s14-rx-decode) (:e acl2::tp-rx-reset))
                   (theory 'minimal-theory)))))
(defthmd s260-rx-carry
  (let ((edge (s260-service-rise prior pins fixed)))
    (and (equal (s260-rx-reg-state (mv-nth 0 edge) fixed) (s260-port-values (s260-rx-paths) (mv-nth 2 edge)))
         (implies (equal (car pins) 1)
                  (equal (s260-port-values (s260-rx-paths) (mv-nth 1 edge)) (s260-rx-reg-state prior fixed)))))
  :hints (("Goal" :use ((:instance stories260k-rtl-clock-carries-serial-and-cursor-registers-into-the-following-sample (group :rx)))
           :in-theory (union-theories '(s260-rx-reg-state s260-rx-paths s260-carried-register-paths
                                        (:e member-equal) (:e eq)) (theory 'minimal-theory)))))
(defthmd s260-reset-saves-receiver
  (equal (s260-rx-reg-state (mv-nth 0 (s260-service-rise prior (list 0 rx) fixed)) fixed)
         (s260-rx-after-reset))
  :hints (("Goal" :use (s260-reset-includes-rx-state
                        stories260k-rtl-reset-initializes-service-parser-uarts-and-core-cursor
                        (:instance s260-rx-carry (pins (list 0 rx)))
                        (:instance s260-extract-agrees-on-measured-paths
                         (paths (s260-rx-paths)) (keys (s260-reset-register-keys))
                         (env (mv-nth 2 (s260-service-rise prior (list 0 rx) fixed)))))
           :in-theory (theory 'minimal-theory))))


(defund s260-binary-pin-context (rst rx)
  (list (cons "clk" 0) (cons "rst_n" rst) (cons "uart_rx" rx)))
(defund s260-unit-pin-pair (rst rx) (list (cons "rst_n" rst) (cons "uart_rx" rx)))
(defthmd s260-checked-pin-readbacks
  (implies (and (bitp rst) (bitp rx))
    (s260-checked-outputs-p (cadr (s260-machine)) '("rst_n" "uart_rx")
                (s260-binary-pin-context rst rx) (s260-unit-pin-pair rst rx)))
  :hints (("Goal" :cases ((equal rst 0) (equal rx 0))
           :in-theory (union-theories '(bitp (:e s260-machine) (:e car) (:e cdr)
                     (:e s260-checked-outputs-p) (:e s260-binary-pin-context) (:e s260-unit-pin-pair))
                     (theory 'minimal-theory)))))
(defthmd s260-own-pins-agree
  (implies (and (bitp rst) (bitp rx))
    (s260-binding-agrees-p (s260-binary-pin-context rst rx) (s260-driving-env prior 0 rst rx fixed)))
  :hints (("Goal" :in-theory (enable s260-binary-pin-context s260-binding-agrees-p
                                bitp s260-driving-env svex-env-lookup))))
(defthmd s260-raw-pin-readback
  (implies (and (bitp rst) (bitp rx))
    (equal (svex-env-extract '("rst_n" "uart_rx")
            (mv-nth 1 (s260-service-half-clock prior 0 rst rx fixed)))
           (s260-unit-pin-pair rst rx)))
  :hints (("Goal" :use (s260-checked-pin-readbacks s260-own-pins-agree
                        (:instance s260-checked-outputs-denote (alist (cadr (s260-machine)))
                         (keys '("rst_n" "uart_rx")) (bindings (s260-binary-pin-context rst rx))
                         (expected (s260-unit-pin-pair rst rx)) (env (s260-driving-env prior 0 rst rx fixed))))
           :in-theory (union-theories '(s260-half-from-driving-env mv-nth (:e zp) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))
(defthmd s260-read-a-pin-pair
  (implies (equal (svex-env-extract '("rst_n" "uart_rx") pre) (s260-unit-pin-pair rst rx))
    (equal (s260-port-values '("rst_n" "uart_rx") pre) (list rst rx)))
  :hints (("Goal" :expand ((:free (e) (svex-env-extract '("rst_n" "uart_rx") e))
                           (:free (e) (svex-env-extract '("uart_rx") e))
                           (:free (e) (svex-env-extract nil e)))
           :in-theory (union-theories '(s260-unit-pin-pair s260-port-values svex-env-fastlookup
                      s260-equal-conses (:e svar) (:e svar-fix) (:e endp) (:e car) (:e cdr)
                      (:e atom) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-rx-input-signals
  (implies (and (bitp (car pins)) (bitp (cadr pins)))
    (let ((pre (mv-nth 1 (s260-service-rise prior pins fixed))))
      (equal (s260-port-values '("rst_n" "uart_rx") pre) (list (car pins) (cadr pins)))))
  :hints (("Goal" :use ((:instance s260-raw-pin-readback (rst (car pins)) (rx (cadr pins)))
                       (:instance s260-read-a-pin-pair (rst (car pins)) (rx (cadr pins))
                          (pre (mv-nth 1 (s260-service-half-clock prior 0 (car pins) (cadr pins) fixed)))))
           :in-theory (union-theories '(s260-service-rise s260-half-shape mv-nth (:e zp) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))


(defthmd s260-one-serial-group-holds
  (implies (and (member-equal group groups) (s260-serial-equations-hold-p groups pre post))
           (s260-serial-group-holds group pre post))
  :hints (("Goal" :induct (len groups)
           :in-theory (union-theories '(s260-serial-equations-hold-p member-equal endp (:induction len))
                                      (theory 'minimal-theory)))))
(defthmd s260-rx-path-arguments
  (equal (s260-port-values (s260-serial-input-paths :rx) pre)
         (append (s260-port-values '("rst_n" "uart_rx") pre)
                 (s260-port-values (s260-rx-paths) pre)))
  :hints (("Goal" :in-theory (enable s260-rx-paths s260-serial-input-paths
                                      s260-serial-output-paths s260-port-values append))))
(defthmd s260-bit-pins-are-four-state
  (implies (bitp a) (4vec-p a))
  :hints (("Goal" :in-theory (enable bitp))))
(defthmd s260-source-rx-rising-edge
  (implies (and (bitp (car pins)) (bitp (cadr pins)))
    (let ((edge (s260-service-rise prior pins fixed)))
      (equal (s260-port-values (s260-rx-paths) (mv-nth 2 edge))
             (s14-rx-next (s260-port-values (s260-rx-paths) (mv-nth 1 edge))
                          (cadr pins) (car pins)))))
  :hints (("Goal" :use (stories260k-rtl-serial-interface-is-the-uarts-parser-and-reply-machine
                    s260-rx-input-signals
                    (:instance s260-one-serial-group-holds (group :rx) (groups *s260-serial-groups*)
                       (pre (mv-nth 1 (s260-service-rise prior pins fixed)))
                       (post (mv-nth 2 (s260-service-rise prior pins fixed))))
                    (:instance s260-rx-group-computes-the-primitive-transition
                       (pin (cadr pins)) (rst (car pins))
                       (vals (s260-port-values (s260-rx-paths) (mv-nth 1 (s260-service-rise prior pins fixed))))))
           :in-theory (union-theories '(s260-rx-input-env s260-rx-paths s260-serial-group-holds
                      s260-rx-path-arguments s260-bit-pins-are-four-state (:e member-equal)
                      (:e s260-serial-nextp) binary-append car-cons cdr-cons (:e endp))
                      (theory 'minimal-theory)))))
(defthmd s260-reset-ignores-pin-list-tail
  (implies (equal (car pins) 0)
           (equal (s260-service-rise prior pins fixed)
                  (s260-service-rise prior (list 0 (cadr pins)) fixed)))
  :hints (("Goal" :in-theory (union-theories '(s260-service-rise car-cons cdr-cons)
                                            (theory 'minimal-theory)))))
(defthmd s260-any-reset-saves-receiver
  (implies (equal (car pins) 0)
    (equal (s260-rx-reg-state (mv-nth 0 (s260-service-rise prior pins fixed)) fixed)
           (s260-rx-after-reset)))
  :hints (("Goal" :use (s260-reset-ignores-pin-list-tail (:instance s260-reset-saves-receiver (rx (cadr pins))))
           :in-theory (theory 'minimal-theory))))
(defthmd s260-rx-and-reference-agree-on-one-edge
  (implies (and (bitp (car pins)) (bitp (cadr pins))
                (s14-rxp (s260-rx-reg-state prior fixed)))
    (let ((after (s260-rx-reg-state (mv-nth 0 (s260-service-rise prior pins fixed)) fixed)))
      (and (s14-rxp after)
           (equal (s14-rx-decode after)
                  (if (equal (car pins) 0) (acl2::tp-rx-reset)
                    (acl2::tp-rx (cadr pins) (s14-rx-decode (s260-rx-reg-state prior fixed))))))))
  :hints (("Goal" :cases ((equal (car pins) 0))
           :use (s260-any-reset-saves-receiver s260-reset-includes-rx-state
                 s260-source-rx-rising-edge s260-rx-carry
                 (:instance s14-rx-step-correspondence (s (s260-rx-reg-state prior fixed))
                            (pin (cadr pins)) (reset (car pins))))
           :in-theory (union-theories '(bitp) (theory 'minimal-theory)))))


(defun s260-observed-uart-receiver-history (trace)
  (if (endp trace) nil
    (cons (s14-rx-decode (s260-port-values (s260-rx-paths) (cadar trace)))
          (s260-observed-uart-receiver-history (cdr trace)))))
(defun s260-reference-uart-receiver-history (pins previous)
  (if (endp pins) nil
    (let ((next (if (equal (caar pins) 0) (acl2::tp-rx-reset) (acl2::tp-rx (cadar pins) previous))))
      (cons next (s260-reference-uart-receiver-history (cdr pins) next)))))
(defthmd s260-receiver-history-from-aligned-state
  (implies (and (acl2::tp-pins-p pins) (s14-rxp (s260-rx-reg-state prior fixed)))
    (equal (s260-observed-uart-receiver-history (s260-source-trace pins prior fixed))
           (s260-reference-uart-receiver-history pins (s14-rx-decode (s260-rx-reg-state prior fixed)))))
  :hints (("Goal" :induct (s260-source-trace pins prior fixed)
           :in-theory (union-theories '(s260-source-trace s260-observed-uart-receiver-history
                          endp car-cons cdr-cons) (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s260-rx-and-reference-agree-on-one-edge (pins (car pins)))
                 (:instance s260-rx-carry (pins (car pins))))
           :expand ((acl2::tp-pins-p pins)
                    (s260-reference-uart-receiver-history pins (s14-rx-decode (s260-rx-reg-state prior fixed)))
                    (s260-source-trace pins prior fixed)
                    (:free (a d) (s260-observed-uart-receiver-history (cons a d))))
           :in-theory (union-theories '(endp car-cons cdr-cons) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-reference-uart-receiver-history pins (s14-rx-decode (s260-rx-reg-state prior fixed))))
           :in-theory (union-theories '(s260-source-trace s260-observed-uart-receiver-history endp
                                  car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-receiver-history-after-compulsory-reset
  (implies (acl2::tp-pins-p history)
    (equal (s260-observed-uart-receiver-history (s260-source-trace (cons '(0 1) history) prior fixed))
           (cons (acl2::tp-rx-reset) (s260-reference-uart-receiver-history history (acl2::tp-rx-reset)))))
  :hints (("Goal" :use (s260-reset-includes-rx-state (:instance s260-reset-saves-receiver (rx 1))
                         (:instance s260-rx-carry (pins '(0 1)))
                         (:instance s260-receiver-history-from-aligned-state (pins history)
                                    (prior (mv-nth 0 (s260-service-rise prior '(0 1) fixed)))))
           :expand ((s260-source-trace (cons '(0 1) history) prior fixed)
                    (:free (a d) (s260-observed-uart-receiver-history (cons a d))))
           :in-theory (union-theories '(endp car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-uart-receiver-refines-the-reference-on-every-post-reset-pin-history
  (implies (acl2::tp-pins-p history)
    (equal (s260-observed-uart-receiver-history (s260-configured-run-from-reset history powerup))
           (cons (acl2::tp-rx-reset) (s260-reference-uart-receiver-history history (acl2::tp-rx-reset)))))
  :hints (("Goal" :in-theory (union-theories '(s260-configured-run-from-reset
                          s260-receiver-history-after-compulsory-reset) (theory 'minimal-theory))))
  :rule-classes nil)
