(in-package "SV")
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-terminal-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *s03-terminal-saved-cdf-positions* '(0 1 2 5 8 9))
(defconst *s03-terminal-saved-cdf-registers*
  (s260-child-paths '("sampler") '("phase" "row" "selected" "row_data" "prefix" "target_work")))

(defun s03-project-terminal-cdf-words (indices saved)
  (if (endp indices) nil
    (cons (nth (car indices) saved) (s03-project-terminal-cdf-words (cdr indices) saved))))

(local (defthmd s03-the-cdf-contact-projection-equals-the-indexed-sampler-expressions
  (and (s03-contact-saved-state-check-p *s03-terminal-saved-cdf-registers*)
       (equal (s03-work-low-equations *s03-terminal-saved-cdf-registers*)
              (s03-project-terminal-cdf-words *s03-terminal-saved-cdf-positions* *s03-source-sampler-state-expressions*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p) (:e s03-work-low-equations)
                                        (:e s03-project-terminal-cdf-words) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-nth-evaluated-sampler-expression
  (implies (and (natp index) (< index (len expressions)))
    (equal (svex-eval (nth index expressions) env)
           (nth index (svexlist-eval expressions env))))
  :hints (("Goal" :induct (nth index expressions)
           :in-theory (enable svexlist-eval)))))

(local (defthmd s03-projecting-six-stored-cdf-words-commutes-with-source-evaluation
  (equal (svexlist-eval (s03-project-terminal-cdf-words *s03-terminal-saved-cdf-positions*
                                                      *s03-source-sampler-state-expressions*) prior)
         (s03-project-terminal-cdf-words *s03-terminal-saved-cdf-positions* (s03-service-sampler-state prior)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-service-sampler-state s03-project-terminal-cdf-words
                                        s03-nth-evaluated-sampler-expression svexlist-eval-of-cons svexlist-eval-nil
                                        nth (:e nth) (:e len) (:e natp) (:e <) (:e endp) (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-physical-pre-edge-cdf-contacts-read-the-terminal-saved-words
  (let ((pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
    (equal (s03-measured-paths *s03-terminal-saved-cdf-registers* pre)
           (s03-project-terminal-cdf-words *s03-terminal-saved-cdf-positions* (s03-service-sampler-state prior))))
  :hints (("Goal"
           :use (s03-the-cdf-contact-projection-equals-the-indexed-sampler-expressions
                 s03-projecting-six-stored-cdf-words-commutes-with-source-evaluation
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-terminal-saved-cdf-registers*))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-terminal-saved-cdf-registers*)
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-released-cdf-contact-environment-inherits-the-six-typed-words
  (implies (and (s03-release-sampling-without-clear-p pre)
                (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* pre))
                (equal (s03-measured-paths *s03-terminal-saved-cdf-registers* pre)
                       (s03-project-terminal-cdf-words *s03-terminal-saved-cdf-positions* saved))
                (s03-local-terminal-cdf-operands-p saved))
    (s03-measured-terminal-cdf-p (s03-cdf-from-observed-registers pre)))
  :hints (("Goal" :in-theory (e/d (s03-release-sampling-without-clear-p s03-source-isolated-sampler-controls-p
                                      s03-measured-paths s03-measured-terminal-cdf-p s03-cdf-live-edge-p
                                      s03-cdf-from-observed-registers s03-local-terminal-cdf-operands-p
                                      s03-project-terminal-cdf-words svex-env-lookup-of-cons-split
                                      s14-old-pin 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup nth)
                           (svex-env-lookup svex-env-fix 4vec-fix unsigned-byte-p integer-range-p))))))

(defthmd s03-a-prepared-source-sampler-prefix-establishes-an-active-run-with-a-3138-clock-budget
  (let ((saved (s03-service-sampler-state prior)))
    (implies (and (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-local-sampling-entry-p scores saved)
                  (s03-released-uncleared-sampling-pin-prefix-p pins prior common)
                  (<= (len pins) 3138))
      (and (s03-active-isolated-sampler-input-history-p (s03-sampler-contact-history pins prior common) saved)
           (equal (car (s03-head-saved-cursor (s03-service-state-after-pins pins prior common))) 0)
           (equal (s03-service-sampler-state (s03-service-state-after-pins pins prior common))
                  (s03-run-uninterrupted-sampler (len pins) saved))
           (implies (< (len pins) 3138)
             (s03-sampled-numeric-timing-cut-ready-p
              (s03-service-sampler-state (s03-service-state-after-pins pins prior common)))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-entry-has-3138-clocks-left (bit-index (nth 17 (s03-service-sampler-state prior))))
                 stories260k-fit03-released-and-uncleared-source-sampling-prefixes-establish-the-measured-active-history
                 (:instance stories260k-fit03-the-actual-isolated-sampler-budget-counts-every-released-active-edge
                            (clocks (len pins)) (saved (s03-service-sampler-state prior))))
           :in-theory (union-theories '(s03-local-sampling-entry-p s03-local-mass-pass-ready-p
                                        s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        s03-saved-local-sampler-clock-budget (:e member-equal) natp (:type-prescription len) (:e <)
                                        (:e equal) (:e not) (:e nth) (:e zp) nth car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-the-last-sampling-edge-has-defined-physical-terminal-cdf-operands
  (b* ((saved (s03-service-sampler-state prior))
       (boundary (s03-service-state-after-pins prefix prior common))
       (pre (mv-nth 1 (s03-configured-source-edge boundary pins common))))
    (implies (and (equal (len prefix) 3137)
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-local-sampling-entry-p scores saved)
                  (s03-released-uncleared-sampling-pin-prefix-p prefix prior common)
                  (s03-release-sampling-without-clear-p pre))
      (s03-measured-terminal-cdf-p (s03-cdf-from-observed-registers pre))))
  :hints (("Goal"
           :use ((:instance s03-a-prepared-source-sampler-prefix-establishes-an-active-run-with-a-3138-clock-budget
                            (pins prefix))
                 (:instance stories260k-fit03-full-numerical-sampler-prepares-the-typed-terminal-crossing-after-3137-clocks
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-physical-pre-edge-cdf-contacts-read-the-terminal-saved-words
                            (prior (s03-service-state-after-pins prefix prior common)))
                 (:instance stories260k-fit03-a-released-active-sampling-edge-keeps-the-core-parked-and-disables-sampler-input-writes
                            (prior (s03-service-state-after-pins prefix prior common)))
                 (:instance s03-the-released-cdf-contact-environment-inherits-the-six-typed-words
                            (pre (mv-nth 1 (s03-configured-source-edge
                                           (s03-service-state-after-pins prefix prior common) pins common)))
                            (saved (s03-service-sampler-state (s03-service-state-after-pins prefix prior common)))))
           :in-theory (union-theories '((:e <) (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)
