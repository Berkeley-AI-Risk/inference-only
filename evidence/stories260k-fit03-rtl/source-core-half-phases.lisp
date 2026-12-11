(in-package "SV")
(include-book "source-core-physical-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))

(defund s03-sampled-core-clock-environment (high prior pins common)
  (let ((env (s03-source-edge-environment prior pins common)))
    (if high (s03-engine-rising-env env) (acons "clk" 0 env))))

(defund s03-greedy-core-clock-environment (high prior pins common)
  (let ((low (s260-driving-env prior 0 (car pins) (cadr pins) common)))
    (if high
        (s260-driving-env (svex-alist-eval (s03-closed-core-transition nil) low)
                          1 (car pins) (cadr pins) common)
      low)))

(defthm stories260k-fit03-the-actual-configured-services-supply-both-core-clock-environments
  (and (equal (mv-nth 0 (s03-configured-source-edge sampled-state pins common))
              (svex-alist-eval (s03-closed-core-transition t)
                (s03-sampled-core-clock-environment t sampled-state pins common)))
       (equal (mv-nth 0 (s260-instrumented-rise greedy-state pins common))
              (svex-alist-eval (s03-closed-core-transition nil)
                (s03-greedy-core-clock-environment t greedy-state pins common))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-configured-source-edge s03-source-edge s260-instrumented-rise
                                        s03-sampled-core-clock-environment s03-greedy-core-clock-environment
                                        s03-closed-core-transition (:e zp) mv-nth car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defund s03-saved-core-parent-variables (sampled)
  (svexlist-vars (nth 5 (s03-closed-core-overlay sampled))))

(defund s03-core-projection-reads-only-saved-delays-p (sampled)
  (let* ((vars (svarlist-fix (s03-saved-core-parent-variables sampled)))
         (declared (svarlist-fix (svex-alist-keys (s03-closed-core-transition sampled)))))
    (and (subsetp-equal vars declared)
         (not (member-equal "clk" vars))
         (not (intersectp-equal vars (list* "rst_n" "uart_rx" *s03-fixed-config-keys*))))))

(local (defthmd s03-both-compiled-core-state-projections-read-only-declared-delay-variables
  (and (s03-core-projection-reads-only-saved-delays-p t)
       (s03-core-projection-reads-only-saved-delays-p nil))
  :hints (("Goal" :in-theory (union-theories '((:e s03-core-projection-reads-only-saved-delays-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-saved-transition-binds-each-declared-delay
  (implies (member-equal (svar-fix key) (svarlist-fix (svex-alist-keys transition)))
    (svex-env-boundp key (svex-alist-eval transition env)))
  :hints (("Goal"
           :in-theory (enable svex-env-boundp-of-svex-alist-eval svex-alist-keys
                              svex-lookup svarlist-fix svar-fix)))))

(local (defthmd s03-a-low-phase-captured-delay-is-read-from-the-saved-words-at-rise
  (implies (and (not (equal (svar-fix key) "clk"))
                (member-equal (svar-fix key) (svarlist-fix (svex-alist-keys transition))))
    (equal (svex-env-lookup key (acons "clk" 1 (append (svex-alist-eval transition low) env)))
           (svex-env-lookup key (svex-alist-eval transition low))))
  :hints (("Goal"
           :use ((:instance s03-evaluating-the-saved-transition-binds-each-declared-delay (env low)))
           :in-theory (union-theories '(svex-env-lookup-of-append svex-env-lookup-of-cons-split acons
                                        (:e svar-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-low-phase-successor-values-agree-with-the-rising-prefix-on-all-captured-delays
  (let* ((saved (svex-alist-eval transition low))
         (high (acons "clk" 1 (append saved env))))
    (implies (and (subsetp-equal (svarlist-fix vars) (svarlist-fix (svex-alist-keys transition)))
                  (not (member-equal "clk" (svarlist-fix vars))))
      (svex-envs-agree vars high saved)))
  :hints (("Goal"
           :use ((:instance s03-a-low-phase-captured-delay-is-read-from-the-saved-words-at-rise
                            (key (svex-envs-disagree-witness vars
                                   (acons "clk" 1 (append (svex-alist-eval transition low) env))
                                   (svex-alist-eval transition low)))))
           :in-theory (union-theories '(svex-envs-agree-by-witness acl2::subsetp-member)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-sampled-rising-context-prepends-the-actual-saved-low-phase
  (equal (s03-sampled-core-clock-environment t prior pins common)
         (acons "clk" 1
           (append (svex-alist-eval (s03-closed-core-transition t)
                                    (s03-sampled-core-clock-environment nil prior pins common))
                   (s03-source-edge-environment prior pins common))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-core-clock-environment s03-engine-rising-env s03-closed-core-transition)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-sampled-rising-environment-agrees-with-the-low-phase-on-the-core-delays
  (svex-envs-agree (s03-saved-core-parent-variables t)
                   (s03-sampled-core-clock-environment t prior pins common)
                   (svex-alist-eval (s03-closed-core-transition t)
                                    (s03-sampled-core-clock-environment nil prior pins common)))
  :hints (("Goal"
           :use (s03-both-compiled-core-state-projections-read-only-declared-delay-variables
                 s03-sampled-rising-context-prepends-the-actual-saved-low-phase
                 (:instance s03-low-phase-successor-values-agree-with-the-rising-prefix-on-all-captured-delays
                            (vars (s03-saved-core-parent-variables t)) (transition (s03-closed-core-transition t))
                            (low (s03-sampled-core-clock-environment nil prior pins common))
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-core-projection-reads-only-saved-delays-p)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-sampled-high-core-state-is-the-physical-low-phase-successor
  (equal (s03-closed-core-states-for-variant t (s03-sampled-core-clock-environment t prior pins common))
         (s03-closed-core-states-for-variant t
           (svex-alist-eval (s03-closed-core-transition t) (s03-sampled-core-clock-environment nil prior pins common))))
  :hints (("Goal"
           :use (s03-the-sampled-rising-environment-agrees-with-the-low-phase-on-the-core-delays
                 (:instance svexlist-eval-when-envs-agree
                            (x (nth 5 (s03-closed-core-overlay t)))
                            (env1 (s03-sampled-core-clock-environment t prior pins common))
                            (env2 (svex-alist-eval (s03-closed-core-transition t)
                                      (s03-sampled-core-clock-environment nil prior pins common)))))
           :in-theory (union-theories '(s03-closed-core-states-for-variant s03-saved-core-parent-variables)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
