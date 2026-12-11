(in-package "SV")
(include-book "source-receiver-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-receiver-state (prior)
  (svexlist-eval *s03-rx-saved-state-expressions* prior))

(local (defthm s03-receiver-state-updates-use-only-saved-registers
  (equal *s03-rx-saved-next-expressions*
         (svexlist-rewrite-top (svexlist-subst *s03-rx-saved-state-expressions* (car *s03-machine*))))
  :rule-classes nil))

(local (defthmd s03-rx-rewrite-substitution-evaluation
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst pat al)) env)
         (svexlist-eval pat (svex-alist-eval al env)))
  :hints (("Goal" :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                             (theory 'minimal-theory))))))

(local (defthmd s03-receiver-state-composition-denotes-the-updated-state
  (equal (svexlist-eval *s03-rx-saved-next-expressions* env)
         (s03-receiver-state (svex-alist-eval (car *s03-machine*) env)))
  :hints (("Goal"
           :use ((:instance s03-rx-rewrite-substitution-evaluation
                            (pat *s03-rx-saved-state-expressions*) (al (car *s03-machine*)))
                 s03-receiver-state-updates-use-only-saved-registers)
           :in-theory (union-theories
                       '(s03-receiver-state (:e svexlist-subst) (:e svexlist-rewrite-top))
                       (theory 'minimal-theory))))))

(defthmd s03-source-receiver-reads-the-updated-delay-state
  (let ((edge (s03-source-edge env)))
    (equal (s03-receiver-state (mv-nth 0 edge))
           (s03-measured-paths *s03-rx-contact-paths* (mv-nth 2 edge))))
  :hints (("Goal"
           :use ((:instance s03-receiver-state-composition-denotes-the-updated-state
                            (env (s03-engine-rising-env env)))
                 (:instance s03-source-rx-register-values-survive-in-the-next-service-state
                            (env (s03-engine-rising-env env)))
                 (:instance s03-measured-paths-denote
                            (paths *s03-rx-contact-paths*) (equations (cadr *s03-machine*))
                            (env (s03-engine-rising-env env))))
           :in-theory (union-theories '(s03-source-edge mv-nth (:e zp) car-cons cdr-cons
                                       (:e s03-known-measured-paths-p) (:e s03-output-keys)
                                       (:e s03-lookup-equations))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-source-serial-port-low-equations
  (equal (svexlist-eval (s03-service-low-equations '("rst_n" "uart_rx")) env)
         (svexlist-eval '((concat 1 "rst_n" 0) (concat 1 "uart_rx" 0)) env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-low-equations '("rst_n" "uart_rx")))
                            (ys '((concat 1 "rst_n" 0) (concat 1 "uart_rx" 0)))))
           :in-theory (union-theories '((:e s03-service-low-equations) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-serial-port-binary-evaluation
  (implies (and (bitp rst) (bitp rx))
           (equal (svexlist-eval '((concat 1 "rst_n" 0) (concat 1 "uart_rx" 0))
                                (list* (cons "rst_n" rst) (cons "uart_rx" rx) env))
                  (list rst rx)))
  :hints (("Goal"
           :in-theory (enable bitp svexlist-eval svex-eval svex-kind svex-call->args svex-call->fn
                              svex-var->name svex-quote->val svex-env-lookup svex-apply 4vec-concat)))))

(defthmd s03-measured-serial-inputs-are-the-configured-pin-pair
  (implies (and (bitp (car pins)) (bitp (cadr pins)))
    (equal (s03-measured-paths '("rst_n" "uart_rx")
                               (mv-nth 1 (s03-configured-source-edge prior pins common)))
           (list (car pins) (cadr pins))))
  :hints (("Goal"
           :use ((:instance s03-source-serial-port-low-equations
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes
                            (paths '("rst_n" "uart_rx"))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-serial-port-binary-evaluation
                            (rst (car pins)) (rx (cadr pins))
                            (env (append (s03-source-config common)
                                         (svex-env-extract (svex-alist-keys (car *s03-machine*)) prior)))))
           :in-theory (union-theories
                       '(s03-configured-source-edge s03-source-edge-environment
                         (:e s03-known-measured-paths-p)) (theory 'minimal-theory)))))

(local (defthmd s03-environment-boundp-is-key-membership
  (iff (svex-env-boundp key env)
       (member-equal (svar-fix key) (acl2::alist-keys env)))
  :hints (("Goal" :in-theory (enable svex-env-boundp acl2::alist-keys-member-hons-assoc-equal)))))

(local (defthmd s03-disjoint-environment-prefix-holds-all-selected-keys
  (implies (not (intersectp-equal (svarlist-fix keys) (acl2::alist-keys prefix)))
    (svex-envs-agree keys (append prefix state-env) state-env))
  :hints (("Goal" :induct (svex-envs-agree keys prefix state-env)
           :in-theory (enable svex-envs-agree s03-environment-boundp-is-key-membership svarlist-fix)))))

(local (defun s03-source-pin-and-configuration-bindings (pins common)
  (list* (cons "rst_n" (car pins)) (cons "uart_rx" (cadr pins)) (s03-source-config common))))

(local (defthmd s03-source-pin-and-configuration-key-list
  (equal (acl2::alist-keys (s03-source-pin-and-configuration-bindings pins common))
         (list* "rst_n" "uart_rx" *s03-sampler-rom-key* (svarlist-fix *s03-common-config-keys*)))
  :hints (("Goal" :in-theory (enable s03-source-pin-and-configuration-bindings s03-source-config
                                     acl2::alist-keys acons)))))

(local (defthmd s03-inherited-environment-does-not-mask-a-saved-rx-delay
  (let* ((keys (svexlist-vars *s03-rx-saved-state-expressions*))
         (saved (svex-env-extract (svex-alist-keys (car *s03-machine*)) prior))
         (bound (s03-source-edge-environment prior pins common)))
    (and (svex-envs-agree keys bound saved) (svex-envs-agree keys saved prior)))
  :hints (("Goal"
           :use ((:instance s03-disjoint-environment-prefix-holds-all-selected-keys
                            (keys (svexlist-vars *s03-rx-saved-state-expressions*))
                            (prefix (s03-source-pin-and-configuration-bindings pins common))
                            (state-env (svex-env-extract (svex-alist-keys (car *s03-machine*)) prior))))
           :in-theory (union-theories '(s03-source-edge-environment s03-source-pin-and-configuration-bindings
                                        svex-envs-agree-of-svex-env-extract binary-append car-cons cdr-cons
                                        s03-source-pin-and-configuration-key-list (:e intersectp-equal)
                                        (:e subsetp-equal) (:e svexlist-vars) (:e svarlist-fix) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-measured-receiver-state-is-independent-of-configuration
  (equal (s03-receiver-state (s03-source-edge-environment prior pins common))
         (s03-receiver-state prior))
  :hints (("Goal"
           :use (s03-inherited-environment-does-not-mask-a-saved-rx-delay
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-rx-saved-state-expressions*)
                            (env1 (s03-source-edge-environment prior pins common))
                            (env2 (svex-env-extract (svex-alist-keys (car *s03-machine*)) prior)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-rx-saved-state-expressions*)
                            (env1 (svex-env-extract (svex-alist-keys (car *s03-machine*)) prior))
                            (env2 prior)))
           :in-theory (union-theories '(s03-receiver-state) (theory 'minimal-theory))))))

(local (defthmd s03-configured-rx-pin-does-not-mask-saved-vector
  (equal (s03-receiver-state (acons "rst_n" value env))
         (s03-receiver-state env))
  :hints (("Goal"
           :use ((:instance s03-disjoint-environment-prefix-holds-all-selected-keys
                            (keys (svexlist-vars *s03-rx-saved-state-expressions*))
                            (prefix (list (cons "rst_n" value))) (state-env env))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-rx-saved-state-expressions*)
                            (env1 (acons "rst_n" value env)) (env2 env)))
           :in-theory (union-theories '(s03-receiver-state binary-append acons
                                        acl2::alist-keys car-cons cdr-cons (:e svarlist-fix)
                                        (:e svexlist-vars) (:e intersectp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-released-receiver-probes-show-the-saved-vector
  (equal (s03-measured-paths *s03-rx-contact-paths*
                              (mv-nth 1 (s03-source-edge (acons "rst_n" 1 env))))
         (s03-receiver-state env))
  :hints (("Goal"
           :use (s03-released-source-rx-before-rise-is-the-delay-state
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes
                            (paths *s03-rx-contact-paths*) (env (acons "rst_n" 1 env))))
           :in-theory (union-theories '(s03-receiver-state (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-released-receiver-pre-probe-reads-saved-state
  (implies (equal (car pins) 1)
    (equal (s03-measured-paths *s03-rx-contact-paths*
                               (mv-nth 1 (s03-configured-source-edge prior pins common)))
           (s03-receiver-state prior)))
  :hints (("Goal"
           :use ((:instance s03-released-receiver-probes-show-the-saved-vector
                            (env (cdr (s03-source-edge-environment prior pins common))))
                 s03-measured-receiver-state-is-independent-of-configuration
                 (:instance s03-configured-rx-pin-does-not-mask-saved-vector
                            (value 1) (env (cdr (s03-source-edge-environment prior pins common)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-source-edge-environment
                                        acons car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-receiver-retains-reset-fields
  (implies (equal (car pins) 0)
    (equal (s03-receiver-state (mv-nth 0 (s03-configured-source-edge prior pins common)))
           '(0 0 0 0 1 1 0 0)))
  :hints (("Goal"
           :use ((:instance s03-source-receiver-reads-the-updated-delay-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-high-equations-denote-the-post-edge-source-probes
                            (paths *s03-rx-contact-paths*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-source-rx-resets-to-the-reference-initial-receiver
                            (env (cdr (s03-source-edge-environment prior pins common)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-source-edge-environment acons
                                        car-cons cdr-cons (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-measured-paths-of-path-append
  (equal (s03-measured-paths (append a b) obs)
         (append (s03-measured-paths a obs) (s03-measured-paths b obs)))
  :hints (("Goal" :induct (s03-measured-paths a obs)))))

(defthm stories260k-fit03-released-source-clock-steps-the-saved-uart-receiver
  (implies (and (equal (car pins) 1) (bitp (cadr pins)))
    (equal (s03-receiver-state (mv-nth 0 (s03-configured-source-edge prior pins common)))
           (s14-rx-next (s03-receiver-state prior) (cadr pins) 1)))
  :hints (("Goal"
           :use (s03-released-receiver-pre-probe-reads-saved-state
                 s03-measured-serial-inputs-are-the-configured-pin-pair
                 (:instance s03-source-receiver-reads-the-updated-delay-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-measured-paths-of-path-append
                            (a '("rst_n" "uart_rx")) (b *s03-rx-contact-paths*)
                            (obs (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-source-uart-rx-step-from-measured-pins-and-registers
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge
                                        (:e bitp) (:e append) (:e consp) (:e car) (:e cdr) cons-equal
                                        car-cons cdr-cons binary-append)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defun s03-uart-receiver-trace (history prior common)
  (if (endp history) nil
    (b* (((mv next & &) (s03-configured-source-edge prior (car history) common)))
      (cons (s14-rx-decode (s03-receiver-state next))
            (s03-uart-receiver-trace (cdr history) next common)))))

(defthm stories260k-fit03-source-receiver-matches-the-reference-on-every-reset-and-rx-history
  (implies (and (acl2::tp-pins-p history) (s14-rxp (s03-receiver-state prior)))
    (equal (s03-uart-receiver-trace history prior common)
           (s14-m1-rx-history history (s14-rx-decode (s03-receiver-state prior)))))
  :hints (("Goal" :induct (s03-uart-receiver-trace history prior common)
           :in-theory (union-theories '(s03-uart-receiver-trace s14-m1-rx-history acl2::tp-pins-p
                                        s03-receiver-retains-reset-fields s14-rx-step-correspondence
                                        bitp endp atom car-cons cdr-cons (:e consp)
                                        (:e s14-rxp) (:e s14-rx-decode) (:e acl2::tp-rx-reset))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-released-source-clock-steps-the-saved-uart-receiver
                            (pins (car history))))
           :cases ((equal (caar history) 0))))
  :rule-classes nil)

(defthm stories260k-fit03-first-reset-starts-the-reference-uart-receiver-for-all-following-pins
  (implies (and (bitp first-rx) (acl2::tp-pins-p history))
    (equal (s03-uart-receiver-trace (cons (list 0 first-rx) history) powerup common)
           (cons (acl2::tp-rx-reset) (s14-m1-rx-history history (acl2::tp-rx-reset)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-source-receiver-matches-the-reference-on-every-reset-and-rx-history
                            (prior (mv-nth 0 (s03-configured-source-edge powerup (list 0 first-rx) common))))
                 (:instance s03-receiver-retains-reset-fields (prior powerup) (pins (list 0 first-rx))))
           :expand ((s03-uart-receiver-trace (cons (list 0 first-rx) history) powerup common))
           :in-theory (union-theories '((:e s14-rxp) (:e s14-rx-decode) (:e acl2::tp-rx-reset) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
