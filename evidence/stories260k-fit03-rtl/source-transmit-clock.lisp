(in-package "SV")
(include-book "source-transmitter-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-post-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-receiver-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-transmit-reply-registers* (strip-cars *s14-reply-fields*))
(defconst *s03-transmit-ready-path* '("tx_ready"))
(defconst *s03-transmit-serial-path* '("uart_tx"))
(defconst *s03-transmit-unit-registers* (strip-cars *s14-tx-fields*))
(defconst *s03-transmit-local-reply-next*
  (append (take 5 *s14-serializer-eqs*) (list *s03-serializer-local-crc*)))

(defconst *s03-transmit-unit-old-vars*
  (s03-delay-keys (append '("rst_n" "byte_valid_i" "byte_i") *s03-transmit-unit-registers*)))

(defconst *s03-transmit-unit-paths*
  (append '("rst_n" "rst_n") *s03-tx-child-input-ports* *s03-tx-local-outputs*))

(defconst *s03-transmit-unit-local-signals* (cons "rst_n" *s03-transmit-unit-old-vars*))

(defconst *s03-transmit-unit-local-next*
  (svexlist-rewrite-top (svexlist-compose *s14-tx-regs* '(("clk" . 1) ((:var "clk" . 1) . 0)))))

(defconst *s03-transmit-unit-saved-expressions*
  (s03-rx-width-equations *s14-tx-fields* (s03-delay-keys *s03-tx-local-outputs*)))

(defconst *s03-transmit-released-unit-pre*
  (svexlist-rewrite-top
   (svexlist-compose (s03-work-low-equations *s03-tx-local-outputs*) '(("rst_n" . 1)))))

(defconst *s03-transmit-unit-next-saved-expressions*
  (with-fast-alist *s03-head-composed-state-transition*
    (svexlist-rewrite-top
     (svexlist-subst *s03-transmit-unit-saved-expressions* *s03-head-composed-state-transition*))))

(local (defthmd s03-checked-uart-saved-word-crops-agree-on-the-released-pre-and-post-samples
  (and (s03-core-probe-miters-pass-p *s03-transmit-released-unit-pre* *s03-transmit-unit-saved-expressions*)
       (s03-core-probe-miters-pass-p (s03-work-high-equations *s03-tx-local-outputs*)
                                     *s03-transmit-unit-next-saved-expressions*))
  :hints (("Goal" :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e s03-work-high-equations))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-transmit-cuts-agree-on-the-current-source-clock
  (and (s03-post-probe-cut-p *s03-transmit-unit-local-signals* *s03-transmit-unit-paths*
                             *s03-tx-local-outputs* *s03-transmit-unit-local-next*)
       (s03-post-probe-cut-p *s14-reply-signals* *s14-reply-signals*
                             *s03-transmit-reply-registers* *s03-transmit-local-reply-next*)
       (s03-pre-probe-cut-p *s14-reply-signals* *s14-reply-signals*
                            *s03-tx-child-input-ports* *s14-tx-child-eqs*)
       (s03-pre-probe-cut-p *s03-transmit-unit-registers* *s03-tx-local-outputs*
                            '("tx_ready" "uart_tx") *s14-tx-outputs*)
       (s03-contact-saved-state-check-p *s03-transmit-reply-registers*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-post-probe-cut-p) (:e s03-pre-probe-cut-p)
                                       (:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))))))

(defund s03-saved-transmitter (prior)
  (list (svexlist-eval (s03-work-low-equations *s03-transmit-reply-registers*) prior)
        (svexlist-eval *s03-transmit-unit-saved-expressions* prior)))

(defund s03-transmitter-readback (ports)
  (list (s03-measured-paths *s03-transmit-reply-registers* ports)
        (s03-measured-paths *s03-tx-local-outputs* ports)))

(defund s03-transmit-command (pre)
  (s03-measured-paths '("rst_n" "respond" "kind" "response_token") pre))

(local (defthmd s03-head-evaluate-high-clock-binding
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-head-evaluate-low-clock-binding
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-head-state-clock-one-has-the-compiled-low-state
  (equal (append (svex-alist-eval *s03-head-cursor-rising-clock-bindings* env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-head-evaluate-high-clock-binding (updates *s03-service-low-state*))
                 s03-head-evaluate-low-clock-binding
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*)))
           :in-theory (union-theories '(s03-engine-rising-env (:e svex-alist-compose) acons binary-append
                                       car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-head-composed-state-transition-denotes-the-next-source-state
  (equal (svex-alist-eval *s03-head-composed-state-transition* env) (mv-nth 0 (s03-work-edge env)))
  :hints (("Goal"
           :use (s03-head-state-clock-one-has-the-compiled-low-state
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-head-cursor-rising-clock-bindings*)))
           :in-theory (union-theories '(s03-work-edge (:e svex-alist-compose) car-cons cdr-cons mv-nth (:e zp))
                                      (theory 'minimal-theory))))))

(defund s03-transmit-compose-saved-probe-expressions (xs transition)
  (with-fast-alist transition
    (svexlist-rewrite-top (svexlist-subst xs transition))))

(local (defthmd s03-transmit-saved-probe-composition-denotes-its-substitution
  (equal (svexlist-eval (s03-transmit-compose-saved-probe-expressions xs transition) env)
         (svexlist-eval xs (svex-alist-eval transition env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-transmit-compose-saved-probe-expressions return-last
                                       svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-transmit-high-state-composition-has-the-work-edge-values
  (equal (svexlist-eval *s03-transmit-unit-next-saved-expressions* env)
         (svexlist-eval *s03-transmit-unit-saved-expressions* (mv-nth 0 (s03-work-edge env))))
  :hints (("Goal"
           :use ((:instance s03-transmit-saved-probe-composition-denotes-its-substitution
                            (xs *s03-transmit-unit-saved-expressions*) (transition *s03-head-composed-state-transition*))
                 s03-head-composed-state-transition-denotes-the-next-source-state)
           :in-theory (union-theories '((:e s03-transmit-compose-saved-probe-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-released-pin-specialization-denotes-the-released-input-env
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose xs '(("rst_n" . 1)))) env)
         (svexlist-eval xs (acons "rst_n" 1 env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose
                                       svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                       car-cons cdr-cons binary-append acons
                                       (:e svar-p) (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluate-transmit-released-unit-terms
  (equal (svexlist-eval *s03-transmit-released-unit-pre* env)
         (svexlist-eval (s03-work-low-equations *s03-tx-local-outputs*) (acons "rst_n" 1 env)))
  :hints (("Goal"
           :use ((:instance s03-released-pin-specialization-denotes-the-released-input-env
                            (xs (s03-work-low-equations *s03-tx-local-outputs*))))
           :in-theory (union-theories '((:e s03-work-low-equations) (:e svexlist-compose) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-transmit-released-pin-prefix-is-the-edge-environment
  (implies (equal (car pins) 1)
    (let* ((env (s03-source-edge-environment prior pins common))
           (xs (s03-work-low-equations *s03-tx-local-outputs*)))
      (equal (svexlist-eval xs (acons "rst_n" 1 env)) (svexlist-eval xs env))))
  :hints (("Goal" :use ((:instance svexlist-eval-when-envs-agree
                                   (x (s03-work-low-equations *s03-tx-local-outputs*))
                                   (env1 (acons "rst_n" 1 (s03-source-edge-environment prior pins common)))
                                   (env2 (s03-source-edge-environment prior pins common))))
           :in-theory (e/d (s03-source-edge-environment svex-envs-agree-by-witness
                            svex-env-fix svex-env-lookup)
                           (svexlist-eval s03-work-low-equations s03-source-config))))))

(defthmd s03-released-source-transmitter-projections-carry-across-the-edge
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (implies (equal (car pins) 1)
           (equal (s03-transmitter-readback pre) (s03-saved-transmitter prior)))
         (equal (s03-transmitter-readback post) (s03-saved-transmitter next))))
  :hints (("Goal"
           :use (s03-transmit-cuts-agree-on-the-current-source-clock
                 s03-checked-uart-saved-word-crops-agree-on-the-released-pre-and-post-samples
                 s03-transmit-released-pin-prefix-is-the-edge-environment
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-transmit-reply-registers*))
                 (:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs *s03-transmit-unit-saved-expressions*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-tx-local-outputs*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-tx-local-outputs*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-core-probe-miters-denote
                            (xs *s03-transmit-released-unit-pre*) (ys *s03-transmit-unit-saved-expressions*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-work-high-equations *s03-tx-local-outputs*))
                            (ys *s03-transmit-unit-next-saved-expressions*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-evaluate-transmit-released-unit-terms (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-transmit-high-state-composition-has-the-work-edge-values
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-saved-transmitter s03-transmitter-readback (:e s03-known-measured-paths-p)
                                       (:e svexlist-vars) (:e svarlist-fix) (:e subsetp-equal) (:e intersectp-equal)
                                       (:e svex-alist-keys) (:e cons))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-the-local-transmitter-output-reads-the-shared-unit-state
  (equal (s14-tx-outputs unit) (svexlist-eval *s14-tx-outputs* (pairlis$ *s03-transmit-unit-registers* unit)))
  :hints (("Goal" :in-theory (union-theories '(s14-tx-outputs return-last (:e strip-cars))
                                             (theory 'minimal-theory))))))

(defthmd s03-measured-transmitter-wire-and-ready-are-the-local-output-decode
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-measured-paths '("tx_ready" "uart_tx") pre)
           (s14-tx-outputs (cadr (s03-transmitter-readback pre)))))
  :hints (("Goal"
           :use (s03-transmit-cuts-agree-on-the-current-source-clock
                 (:instance s03-the-local-transmitter-output-reads-the-shared-unit-state
                            (unit (s03-measured-paths *s03-tx-local-outputs* (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-transmit-unit-registers*) (inputs *s03-tx-local-outputs*)
                            (outputs '("tx_ready" "uart_tx")) (expressions *s14-tx-outputs*)))
           :in-theory (union-theories '(s03-transmitter-readback car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defund s03-transmit-serializer-env (saved command)
  (pairlis$ *s14-reply-signals*
            (append (car saved) (cdr command) (list (car (s14-tx-outputs (cadr saved))) (car command)))))

(defund s03-transmit-local-edge (saved command)
  (let* ((env (s03-transmit-serializer-env saved command))
         (inputs (svexlist-eval *s14-tx-child-eqs* env)))
    (list (svexlist-eval *s03-transmit-local-reply-next* env)
          (s14-tx-next (cadr saved) (car command) (car inputs) (cadr inputs)))))

(local (defthmd s03-the-transmitter-clock-substitution-installs-the-two-clock-bindings
  (equal (svexlist-eval (svexlist-rewrite-top
                        (svexlist-compose xs '(("clk" . 1) ((:var "clk" . 1) . 0)))) env)
         (svexlist-eval xs (list* (cons "clk" 1) (s14-old-pin "clk" 0) env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose
                                       binary-append svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                       car-cons cdr-cons (:e s14-old-pin) (:e svar-p)
                                       (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-transmitter-unit-contacts-assemble-the-shared-primitive-environment
  (equal (pairlis$ *s03-transmit-unit-local-signals* (list* rst rst valid data unit))
         (list* (cons "rst_n" rst) (s14-old-pin "rst_n" rst)
                (s14-old-pin "byte_valid_i" valid) (s14-old-pin "byte_i" data)
                (s14-field-env *s14-tx-fields* unit)))
  :hints (("Goal" :in-theory (enable pairlis$ s14-field-env s14-old-pin)))))

(local (defthmd s03-transmit-child-eval-agrees-with-the-shared-primitive-step
  (equal (svexlist-eval *s03-transmit-unit-local-next*
           (pairlis$ *s03-transmit-unit-local-signals* (list* rst rst valid data unit)))
         (s14-tx-next unit rst valid data))
  :hints (("Goal"
           :use ((:instance s03-the-transmitter-clock-substitution-installs-the-two-clock-bindings
                            (xs *s14-tx-regs*)
                            (env (pairlis$ *s03-transmit-unit-local-signals* (list* rst rst valid data unit)))))
           :in-theory (union-theories '(s14-tx-next return-last binary-append car-cons cdr-cons
                                       s03-transmitter-unit-contacts-assemble-the-shared-primitive-environment
                                       (:e svexlist-compose) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-transmit-post-phase-projections-follow-their-local-inputs
  (let ((pre (mv-nth 1 (s03-work-edge env)))
        (post (mv-nth 2 (s03-work-edge env))))
    (and (equal (s03-measured-paths *s03-transmit-reply-registers* post)
                (svexlist-eval *s03-transmit-local-reply-next*
                    (pairlis$ *s14-reply-signals* (s03-measured-paths *s14-reply-signals* pre))))
         (equal (s03-measured-paths *s03-tx-local-outputs* post)
                (svexlist-eval *s03-transmit-unit-local-next*
                    (pairlis$ *s03-transmit-unit-local-signals*
                              (s03-measured-paths *s03-transmit-unit-paths* pre))))
         (equal (s03-measured-paths *s03-tx-child-input-ports* pre)
                (svexlist-eval *s14-tx-child-eqs*
                    (pairlis$ *s14-reply-signals* (s03-measured-paths *s14-reply-signals* pre))))))
  :hints (("Goal"
           :use (s03-transmit-cuts-agree-on-the-current-source-clock
                 (:instance s03-checked-post-probe-cut-evaluates-the-observed-inputs-on-the-actual-clock
                            (locals *s14-reply-signals*) (inputs *s14-reply-signals*)
                            (outputs *s03-transmit-reply-registers*) (expressions *s03-transmit-local-reply-next*))
                 (:instance s03-checked-post-probe-cut-evaluates-the-observed-inputs-on-the-actual-clock
                            (locals *s03-transmit-unit-local-signals*) (inputs *s03-transmit-unit-paths*)
                            (outputs *s03-tx-local-outputs*) (expressions *s03-transmit-unit-local-next*))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s14-reply-signals*) (inputs *s14-reply-signals*)
                            (outputs *s03-tx-child-input-ports*) (expressions *s14-tx-child-eqs*)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-measured-transmit-contact-lists-assemble-the-local-environment
  (let ((unit (cadr (s03-transmitter-readback pre)))
        (ready (car (s03-measured-paths '("tx_ready" "uart_tx") pre)))
        (inputs (s03-measured-paths *s03-tx-child-input-ports* pre))
        (command (s03-transmit-command pre)))
    (and (equal (s03-measured-paths *s14-reply-signals* pre)
                (append (car (s03-transmitter-readback pre)) (cdr command) (list ready (car command))))
         (equal (s03-measured-paths *s03-transmit-unit-paths* pre)
                (list* (car command) (car command) (car inputs) (cadr inputs) unit))))
  :hints (("Goal" :in-theory (enable s03-transmitter-readback s03-transmit-command s03-measured-paths)))))

(defthm stories260k-fit03-actual-serializer-and-uart-registers-follow-each-measured-response-clock
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (equal (car pins) 1)
      (equal (s03-saved-transmitter next)
           (s03-transmit-local-edge (s03-saved-transmitter prior) (s03-transmit-command pre)))))
  :hints (("Goal"
           :use (s03-released-source-transmitter-projections-carry-across-the-edge
                 (:instance s03-measured-transmitter-wire-and-ready-are-the-local-output-decode
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-transmit-post-phase-projections-follow-their-local-inputs
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-measured-transmit-contact-lists-assemble-the-local-environment
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-transmit-child-eval-agrees-with-the-shared-primitive-step
                            (rst (car (s03-transmit-command (mv-nth 1 (s03-work-edge
                                                   (s03-source-edge-environment prior pins common))))))
                            (valid (car (s03-measured-paths *s03-tx-child-input-ports*
                                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (data (cadr (s03-measured-paths *s03-tx-child-input-ports*
                                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (unit (cadr (s03-saved-transmitter prior)))))
           :in-theory (union-theories '(s03-transmit-local-edge s03-transmit-serializer-env
                                       s03-transmitter-readback cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
