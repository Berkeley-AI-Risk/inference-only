(in-package "SV")
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/sets" :dir :system))

(local (defthmd s03-a-probe-key-outside-the-equations-is-unbound-in-their-evaluation
  (implies (and (svar-p key) (not (member-equal key (svex-alist-keys equations))))
    (not (svex-env-boundp key (svex-alist-eval equations env))))
  :hints (("Goal"
           :in-theory (enable svex-env-boundp-of-svex-alist-eval svex-lookup
                              acl2::alist-keys-member-hons-assoc-equal)))))

(local (defthmd s03-unrelated-supplemental-equations-do-not-alter-an-observed-path
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s03-measured-paths paths (append (svex-alist-eval equations env) base))
           (s03-measured-paths paths base)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths intersectp-equal
                            svex-env-lookup-of-append s03-a-probe-key-outside-the-equations-is-unbound-in-their-evaluation)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(local (defthmd s03-the-supplemental-observer-table-has-no-base-reset-gate
  (not (intersectp-equal (s03-output-keys *s03-observed-reset-pre-paths*)
                         (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-reset-zero-gate-vector-is-preserved-in-the-complete-core-observation
  (implies (s03-all-observed-pins-zero-p *s03-observed-reset-pre-paths* pre)
    (s03-all-observed-pins-zero-p *s03-observed-reset-pre-paths*
                                 (mv-nth 0 (s03-core-effect-probe-pair env pre post))))
  :hints (("Goal"
           :use (s03-the-supplemental-observer-table-has-no-base-reset-gate
                 (:instance s03-unrelated-supplemental-equations-do-not-alter-an-observed-path
                            (paths *s03-observed-reset-pre-paths*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (base pre))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-observed-reset-pre-paths*) (sample pre))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-observed-reset-pre-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env pre post)))))
           :in-theory (union-theories '(s03-core-effect-probe-pair (:e zp) mv-nth car-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-reset-busy-vector-gives-two-fully-disabled-iterative-post-ports
  (implies (equal (s03-measured-paths *s03-core-issue-busy-paths* post) '(0 0))
    (and (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
         (equal (s260-pin '("core" "root" . "busy_q") post) 0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal (:e svar) (:e equal) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-source-and-work-pre-probes-report-the-same-reset-pin
  (equal (s260-pin "rst_n" (mv-nth 1 (s03-source-edge env)))
         (s260-pin "rst_n" (mv-nth 1 (s03-work-edge env))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n"))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal (:e s03-known-measured-paths-p)
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-first-sampler-service-input-is-its-reset-pin
  (equal (car (s03-measured-paths *s03-sampler-service-paths* pre))
         (s260-pin "rst_n" pre))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin) (svex-env-lookup))))))

(local (defthmd s03-reset-zero-gates-suppress-all-three-sampler-command-contacts
  (implies (s03-all-observed-pins-zero-p *s03-observed-reset-pre-paths* pre)
    (and (equal (s260-pin "rst_n" pre) 0)
         (equal (s260-pin "clear" pre) 0)
         (equal (s260-pin "seed_write" pre) 0)))
  :hints (("Goal"
           :use ((:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path "rst_n") (paths *s03-observed-reset-pre-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path "clear") (paths *s03-observed-reset-pre-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path "seed_write") (paths *s03-observed-reset-pre-paths*) (sample pre)))
           :in-theory (union-theories '((:e member-equal)) (theory 'minimal-theory))))))

(local (defthmd s03-a-measured-source-reset-suppresses-the-configured-sampler-score-observer
  (let* ((env (s03-source-edge-environment prior pins common))
         (pre (mv-nth 1 (s03-work-edge env))))
    (implies (s03-all-observed-pins-zero-p *s03-observed-reset-pre-paths* pre)
      (equal (s03-sampler-observed-score-effects prior pins common owner) nil)))
  :hints (("Goal"
           :use ((:instance s03-source-and-work-pre-probes-report-the-same-reset-pin
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-reset-zero-gates-suppress-all-three-sampler-command-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-sampler-observed-score-effects s03-configured-source-edge
                                        s03-the-first-sampler-service-input-is-its-reset-pin (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-core-event-projection-of-an-asserted-reset-is-empty
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre post) (s03-work-edge env))
       ((mv core-pre core-post) (s03-core-effect-probe-pair env pre post)))
    (implies (equal (car pins) 0)
      (equal (s03-core-effect-observation core-pre core-post owner earlier-reads)
             (mv nil nil nil))))
  :hints (("Goal"
           :use (stories260k-fit03-an-asserted-source-reset-suppresses-all-observed-work-enables-and-drives-idle-tx
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-observed-reset-pre-paths*)
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-a-reset-zero-gate-vector-is-preserved-in-the-complete-core-observation
                            (env (s03-source-edge-environment prior pins common))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-extended-work-observer-post-snapshot-reads-the-certified-iterative-busy-values
                            (env (s03-source-edge-environment prior pins common))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-a-reset-busy-vector-gives-two-fully-disabled-iterative-post-ports
                                        s03-zeroed-observed-work-gates-preserve-no-core-or-tape-events
                                        mv-nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-reset-observer-has-a-high-uart-pin-word
  (implies (equal (s03-measured-paths '("uart_tx") post) '(1))
    (equal (s260-pin-word (s260-pin "uart_tx" post) 1 nil) 1))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal
                                        (:e s260-pin-word) (:e svar) (:e equal) (:e endp))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-source-reset-clock-emits-only-reset-and-an-idle-tx-and-clears-ownership
  (b* (((mv & record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (equal (car pins) 0)
      (and (equal record '(((:uart-tx . 1)) ((:reset))))
           (equal ghost-next nil))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-an-asserted-source-reset-suppresses-all-observed-work-enables-and-drives-idle-tx
                            (common (s260-source-configuration)))
                 (:instance s03-the-core-event-projection-of-an-asserted-reset-is-empty
                            (common (s260-source-configuration)) (owner (car ghost)) (earlier-reads (cadr ghost)))
                 (:instance s03-a-measured-source-reset-suppresses-the-configured-sampler-score-observer
                            (common (s260-source-configuration)) (owner (car ghost)))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-observed-reset-pre-paths*)
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins
                                                          (s260-source-configuration)))))))
           :in-theory (union-theories '(s03-observe-sampled-source-edge s03-observed-sampler-command-effects
                                        s03-observed-sampler-phase-effects s03-sampled-observer-next-ownership
                                        s03-reset-zero-gates-suppress-all-three-sampler-command-contacts
                                        s03-the-reset-observer-has-a-high-uart-pin-word
                                        s260-effect-rows mv-nth car-cons cdr-cons endp (:e member-equal)
                                        (:e binary-+) (:e equal) (:e append) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
