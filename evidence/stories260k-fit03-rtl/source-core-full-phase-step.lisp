(in-package "SV")
(include-book "source-core-half-phases"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-live-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))

(local (defthmd s03-a-disjoint-environment-prefix-does-not-mask-a-saved-core-word
  (implies (not (intersectp-equal (svarlist-fix keys) (acl2::alist-keys prefix)))
    (svex-envs-agree keys (append prefix env) env))
  :hints (("Goal" :induct (svex-envs-agree keys prefix env)
           :in-theory (enable svex-envs-agree svex-env-boundp
                              acl2::alist-keys-member-hons-assoc-equal svarlist-fix)))))

(defund s03-greedy-core-clock-fixed-prefix (clock pins common)
  (list* (cons "clk" clock) (cons "rst_n" (car pins)) (cons "uart_rx" (cadr pins))
         (svex-env-extract (s260-path-keys *s260-fixed-input-paths*) common)))

(local (defthmd s03-greedy-port-bindings-read-a-disjoint-set-from-the-saved-core-registers
  (not (intersectp-equal (svarlist-fix (s03-saved-core-parent-variables nil))
                         (list* "clk" "rst_n" "uart_rx" (svarlist-fix (s260-path-keys *s260-fixed-input-paths*)))) )
  :hints (("Goal" :in-theory (union-theories '((:e s03-saved-core-parent-variables) (:e s260-path-keys)
                                              (:e svarlist-fix) (:e intersectp-equal))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-greedy-clock-prefix-does-not-mask-the-core-delays
  (equal (s03-closed-core-states-for-variant nil (s260-driving-env prior clock (car pins) (cadr pins) common))
         (s03-closed-core-states-for-variant nil prior))
  :hints (("Goal"
           :use (s03-greedy-port-bindings-read-a-disjoint-set-from-the-saved-core-registers
                 (:instance s03-a-disjoint-environment-prefix-does-not-mask-a-saved-core-word
                            (keys (s03-saved-core-parent-variables nil))
                            (prefix (s03-greedy-core-clock-fixed-prefix clock pins common)) (env prior))
                 (:instance svexlist-eval-when-envs-agree
                            (x (nth 5 (s03-closed-core-overlay nil)))
                            (env1 (s260-driving-env prior clock (car pins) (cadr pins) common)) (env2 prior)))
           :in-theory (union-theories '(s03-greedy-core-clock-fixed-prefix s260-driving-env
                                        s03-saved-core-parent-variables s03-closed-core-states-for-variant
                                        alist-keys-of-svex-env-extract acl2::alist-keys-of-cons
                                        binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-greedy-high-core-state-is-the-physical-low-phase-successor
  (equal (s03-closed-core-states-for-variant nil (s03-greedy-core-clock-environment t prior pins common))
         (s03-closed-core-states-for-variant nil
           (svex-alist-eval (s03-closed-core-transition nil) (s03-greedy-core-clock-environment nil prior pins common))))
  :hints (("Goal"
           :use ((:instance s03-the-greedy-clock-prefix-does-not-mask-the-core-delays
                            (clock 1) (prior (svex-alist-eval (s03-closed-core-transition nil)
                                               (s03-greedy-core-clock-environment nil prior pins common)))))
           :in-theory (union-theories '(s03-greedy-core-clock-environment)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defund s03-matching-physical-core-phase-inputs-p (sampled greedy)
  (let ((pc (svex-env-lookup *s03-old-core-pc-key* (s03-standalone-core-entering-environment t sampled))))
    (and (natp pc) (< pc 99)
         (equal (svex-env-extract *s03-common-config-keys* sampled) (svex-env-extract *s03-common-config-keys* greedy))
         (equal (svex-env-lookup (make-svar :name '("core" . "weight_rom")) sampled)
                (svex-env-lookup (make-svar :name '("core" . "weight_rom")) greedy))
         (equal (s03-measured-paths *s03-core-live-port-paths* (svex-alist-eval (s03-core-live-port-table t) sampled))
                (s03-measured-paths *s03-core-live-port-paths* (svex-alist-eval (s03-core-live-port-table nil) greedy))))))

(local (defthmd s03-when-measured-phase-inputs-and-entering-core-match-the-physical-successors-match
  (implies (and (s03-matching-physical-core-phase-inputs-p sampled greedy)
                (equal (s03-closed-core-states-for-variant t sampled) (s03-closed-core-states-for-variant nil greedy)))
    (equal (s03-closed-core-states-for-variant t (svex-alist-eval (s03-closed-core-transition t) sampled))
           (s03-closed-core-states-for-variant nil (svex-alist-eval (s03-closed-core-transition nil) greedy))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-matching-measured-live-ports-and-weight-rom-bind-the-same-eight-core-inputs
                            (sampled-env sampled) (greedy-env greedy))
                 (:instance stories260k-fit03-matching-physical-registers-live-ports-and-configuration-give-the-same-pre-head-core-step
                            (sampled-high sampled) (greedy-high greedy)))
           :in-theory (union-theories '(s03-matching-physical-core-phase-inputs-p)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-actual-pre-head-source-clocks-preserve-core-agreement-with-matching-ports-in-both-phases
  (b* ((slow (s03-sampled-core-clock-environment nil sampled-state pins common))
       (glow (s03-greedy-core-clock-environment nil greedy-state pins common))
       (shigh (s03-sampled-core-clock-environment t sampled-state pins common))
       (ghigh (s03-greedy-core-clock-environment t greedy-state pins common)))
    (implies (and (s03-matching-physical-core-phase-inputs-p slow glow)
                  (s03-matching-physical-core-phase-inputs-p shigh ghigh)
                  (equal (s03-closed-core-states-for-variant t slow) (s03-closed-core-states-for-variant nil glow)))
      (equal (s03-closed-core-states-for-variant t (mv-nth 0 (s03-configured-source-edge sampled-state pins common)))
             (s03-closed-core-states-for-variant nil (mv-nth 0 (s260-instrumented-rise greedy-state pins common))))))
  :hints (("Goal"
           :use (stories260k-fit03-the-actual-configured-services-supply-both-core-clock-environments
                 (:instance stories260k-fit03-the-sampled-high-core-state-is-the-physical-low-phase-successor
                            (prior sampled-state))
                 (:instance stories260k-fit03-the-greedy-high-core-state-is-the-physical-low-phase-successor
                            (prior greedy-state))
                 (:instance s03-when-measured-phase-inputs-and-entering-core-match-the-physical-successors-match
                            (sampled (s03-sampled-core-clock-environment nil sampled-state pins common))
                            (greedy (s03-greedy-core-clock-environment nil greedy-state pins common)))
                 (:instance s03-when-measured-phase-inputs-and-entering-core-match-the-physical-successors-match
                            (sampled (s03-sampled-core-clock-environment t sampled-state pins common))
                            (greedy (s03-greedy-core-clock-environment t greedy-state pins common))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
