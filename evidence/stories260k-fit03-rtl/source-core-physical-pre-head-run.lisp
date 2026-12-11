(in-package "SV")
(include-book "source-core-parent-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-phase-configuration"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-saved-low-phase"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))

(local (defthmd s03-a-parent-prefix-disjoint-from-the-core-delays-preserves-their-values
  (implies (not (intersectp-equal (svarlist-fix keys) (acl2::alist-keys prefix)))
    (svex-envs-agree keys (append prefix prior) prior))
  :hints (("Goal" :induct (svex-envs-agree keys prefix prior)
           :in-theory (enable svex-envs-agree svex-env-boundp
                              acl2::alist-keys-member-hons-assoc-equal svarlist-fix)))))

(local (defthmd s03-the-greedy-parent-inputs-are-disjoint-from-the-saved-core-delays
  (not (intersectp-equal (svarlist-fix (s03-saved-core-parent-variables nil))
                         (list* "clk" "rst_n" "uart_rx" (svarlist-fix (s260-path-keys *s260-fixed-input-paths*)))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-saved-core-parent-variables) (:e s260-path-keys)
                                        (:e svarlist-fix) (:e intersectp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-greedy-low-phase-prefix-agrees-on-all-saved-delays
  (equal (s03-closed-core-states-for-variant nil (s03-greedy-core-clock-environment nil prior pins common))
         (s03-closed-core-states-for-variant nil prior))
  :hints (("Goal"
           :use (s03-the-greedy-parent-inputs-are-disjoint-from-the-saved-core-delays
                 (:instance s03-a-parent-prefix-disjoint-from-the-core-delays-preserves-their-values
                            (keys (s03-saved-core-parent-variables nil))
                            (prefix (s03-greedy-core-clock-fixed-prefix 0 pins common)))
                 (:instance svexlist-eval-when-envs-agree
                            (x (nth 5 (s03-closed-core-overlay nil)))
                            (env1 (s260-driving-env prior 0 (car pins) (cadr pins) common))
                            (env2 prior)))
           :in-theory (union-theories '(s03-greedy-core-clock-environment s03-closed-core-states-for-variant
                                        s03-greedy-core-clock-fixed-prefix s03-saved-core-parent-variables
                                        s260-driving-env alist-keys-of-svex-env-extract acl2::alist-keys-of-cons
                                        binary-append car-cons cdr-cons (:e not))
                                      (theory 'minimal-theory))))))

(defund s03-physical-parent-phase-matches-p (high sampled greedy pins common)
  (b* ((senv (s03-sampled-core-clock-environment high sampled pins common))
       (genv (s03-greedy-core-clock-environment high greedy pins common))
       (pc (svex-env-lookup *s03-old-core-pc-key* (s03-standalone-core-entering-environment t senv))))
    (and (natp pc) (< pc 99)
         (equal (s03-measured-paths *s03-core-parent-service-paths*
                                    (svex-alist-eval (s03-core-live-port-table t) senv))
                (s03-measured-paths *s03-core-parent-service-paths*
                                    (svex-alist-eval (s03-core-live-port-table nil) genv))))))

(local (defthmd s03-matching-parent-service-probes-supply-matching-live-core-inputs
  (implies (s03-physical-parent-phase-matches-p high sampled greedy pins common)
    (s03-matching-physical-core-phase-inputs-p
      (s03-sampled-core-clock-environment high sampled pins common)
      (s03-greedy-core-clock-environment high greedy pins common)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-both-actual-service-clock-phases-inherit-every-shared-configuration-word
                            (s sampled) (g greedy))
                 (:instance stories260k-fit03-both-actual-cores-take-their-nonweight-inputs-from-the-same-seven-service-probes
                            (sampled t) (env (s03-sampled-core-clock-environment high sampled pins common)))
                 (:instance stories260k-fit03-both-actual-cores-take-their-nonweight-inputs-from-the-same-seven-service-probes
                            (sampled nil) (env (s03-greedy-core-clock-environment high greedy pins common))))
           :in-theory (union-theories '(s03-matching-physical-core-phase-inputs-p
                                        s03-physical-parent-phase-matches-p (:e booleanp))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-both-physical-cores-preserve-saved-state-agreement-through-a-matched-parent-clock
  (implies (and (s03-physical-parent-phase-matches-p nil sampled greedy pins common)
                (s03-physical-parent-phase-matches-p t sampled greedy pins common)
                (equal (s03-closed-core-states-for-variant t sampled)
                       (s03-closed-core-states-for-variant nil greedy)))
    (equal (s03-closed-core-states-for-variant t (mv-nth 0 (s03-configured-source-edge sampled pins common)))
           (s03-closed-core-states-for-variant nil (mv-nth 0 (s260-instrumented-rise greedy pins common)))))
  :hints (("Goal"
           :use ((:instance s03-matching-parent-service-probes-supply-matching-live-core-inputs (high nil))
                 (:instance s03-matching-parent-service-probes-supply-matching-live-core-inputs (high t))
                 (:instance stories260k-fit03-configuring-the-low-clock-leaves-the-physical-entering-core-saved-words-unchanged
                            (prior sampled))
                 (:instance s03-the-greedy-low-phase-prefix-agrees-on-all-saved-delays (prior greedy))
                 (:instance stories260k-fit03-the-actual-pre-head-source-clocks-preserve-core-agreement-with-matching-ports-in-both-phases
                            (sampled-state sampled) (greedy-state greedy)))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defun s03-run-paired-pre-head-clocks (history sampled greedy common)
  (if (endp history) (mv sampled greedy t)
    (b* ((pins (car history))
         ((mv sampled-next & &) (s03-configured-source-edge sampled pins common))
         ((mv greedy-next & &) (s260-instrumented-rise greedy pins common))
         ((mv sampled-end greedy-end matched)
          (s03-run-paired-pre-head-clocks (cdr history) sampled-next greedy-next common)))
      (mv sampled-end greedy-end
          (and (s03-physical-parent-phase-matches-p nil sampled greedy pins common)
               (s03-physical-parent-phase-matches-p t sampled greedy pins common)
               matched)))))

(defthm stories260k-fit03-the-paired-physical-pre-head-run-preserves-the-shared-core-state-projection
  (b* (((mv sampled-end greedy-end matched)
        (s03-run-paired-pre-head-clocks history sampled greedy common)))
    (implies (and matched
                  (equal (s03-closed-core-states-for-variant t sampled)
                         (s03-closed-core-states-for-variant nil greedy)))
      (equal (s03-closed-core-states-for-variant t sampled-end)
             (s03-closed-core-states-for-variant nil greedy-end))))
  :hints (("Goal"
           :induct (s03-run-paired-pre-head-clocks history sampled greedy common)
           :in-theory (union-theories '(s03-run-paired-pre-head-clocks
                                        (:induction s03-run-paired-pre-head-clocks)
                                        mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-both-physical-cores-preserve-saved-state-agreement-through-a-matched-parent-clock
                            (pins (car history))))))
  :rule-classes nil)
