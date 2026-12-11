(in-package "SV")
(include-book "source-sampled-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-transmit-mode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-before-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-head-score-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-the-parser-sampler-phase-and-row-are-the-first-two-saved-words
  (equal (take 2 words) (list (car words) (cadr words)))
  :hints (("Goal" :in-theory (enable take)))))

(local (defthmd s03-the-working-parser-probes-read-the-saved-phase-and-core-busy
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env)))
    (and (equal (s260-pin "core_busy" pre) (car (s03-pre-head-saved-cursor prior)))
         (equal (s03-measured-paths *s03-sampler-pre-source-paths* pre)
                (list (s260-pin "rst_n" pre) (s260-pin "clear" pre)
                      (car (s03-service-sampler-state prior)) (cadr (s03-service-sampler-state prior))))))
  :hints (("Goal"
           :use ((:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pins common)))
                 s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 s03-the-measured-phase-and-row-read-the-first-two-saved-sampler-words)
           :in-theory (union-theories '(s03-measured-paths s260-pin s03-the-parser-sampler-phase-and-row-are-the-first-two-saved-words
                                               car-cons cdr-cons cons-equal
                                        (:e endp) (:e svar) (:e zp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-sampler-done-equation-is-zero-when-its-actual-phase-is-zero
  (equal (svexlist-eval (list (car *s03-done-equations*))
           (pairlis$ *s03-sampler-done-cut-keys* (list rst clear 0 row)))
         '(0))
  :hints (("Goal"
           :use ((:instance s260-specialized-expressions-denote
                            (xs (list (car *s03-done-equations*)))
                            (bindings (list (s14-old-pin "phase" 0)))
                            (env (pairlis$ *s03-sampler-done-cut-keys* (list rst clear 0 row)))))
           :in-theory (union-theories '(s14-old-pin s260-binding-agrees-p pairlis$
                                        svex-env-lookup-of-cons-split cons-equal
                                        car-cons cdr-cons (:e s260-specialize-expressions)
                                        (:e svar) (:e svar-p) (:e svar-fix) (:e 4vec-fix) (:e equal) (:e endp)
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-released-working-inputs-present-reset-busy-and-done-to-the-parser
  (b* (((mv & configured &) (s03-configured-source-edge prior pins common)))
    (implies (and (equal (car pins) 1) (equal (car (s03-pre-head-saved-cursor prior)) 1)
                  (equal (car (s03-service-sampler-state prior)) 0))
      (and (equal (s260-pin "rst_n" configured) 1)
           (equal (s260-pin "core_busy" configured) 1)
           (equal (s260-pin "sample_busy" configured) 0)
           (equal (s260-pin "done" configured) 0))))
  :hints (("Goal"
           :use (s03-the-working-parser-probes-read-the-saved-phase-and-core-busy
                 s03-the-work-clock-measures-the-binary-reset-input
                 stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-sampler-done-cut-keys*) (inputs *s03-sampler-pre-source-paths*)
                            (outputs '("done" "sample_busy")) (expressions *s03-done-equations*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-sampler-done-equation-is-zero-when-its-actual-phase-is-zero
                            (rst (s260-pin "rst_n" (mv-nth 1 (s03-work-edge
                                                   (s03-source-edge-environment prior pins common)))))
                            (clear (s260-pin "clear" (mv-nth 1 (s03-work-edge
                                                       (s03-source-edge-environment prior pins common)))))
                            (row (cadr (s03-service-sampler-state prior))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "core_busy" "sample_busy" "done"))
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths s260-pin
                                        svexlist-eval-of-cons svexlist-eval-nil car-cons cdr-cons cons-equal
                                        (:e s03-pre-probe-cut-p)
                                        (:e svar) (:e endp) (:e s03-known-measured-paths-p)
                                        (:e bitp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-matched-command-header-carries-its-actual-measured-wait-counter
  (implies (s03-physical-packet-header-state-p pre partial wait length 1 0 0 0)
    (equal (nth 9 (s03-measured-paths *s03-packet-inputs* pre)) wait))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths
                                        nth car-cons cdr-cons
                                        (:e binary-+) (:e zp) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-released-working-clock-derives-its-parser-header-from-related-saved-state
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-configured-source-edge prior pin common))
       (partial (acl2::tp-get :partial sampled))
       (wait (nth 9 (s03-measured-paths *s03-packet-inputs* pre))))
    (implies (and (equal (car pin) 1) (equal (car (s03-pre-head-saved-cursor prior)) 1)
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (s03-service-command-state-matches-reference-p prior sampled)
                  (s03-saved-parser-fields-defined-p prior)
                  (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
                  (unsigned-byte-p 8 (len (acl2::tp-get :tape sampled)))
                  (implies (equal (cadr partial) 3) (natp (acl2::tp-get :wait sampled))))
      (and (s03-physical-packet-header-state-p pre partial wait (len (acl2::tp-get :tape sampled)) 1 0 0 0)
           (implies (equal (cadr partial) 3) (equal wait (acl2::tp-get :wait sampled))))))
  :hints (("Goal"
           :use ((:instance s03-the-released-working-inputs-present-reset-busy-and-done-to-the-parser
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                            (pins pin) (common (s260-source-configuration)) (cursor tx-cursor) (tx nil))
                 (:instance s03-the-physical-command-header-follows-from-related-defined-parser-fields-and-measured-controls
                            (pins pin) (common (s260-source-configuration)) (reference sampled)
                            (core-busy 1) (sample-busy 0) (done 0) (winner 0))
                 (:instance s03-the-matched-command-header-carries-its-actual-measured-wait-counter
                            (pre (mv-nth 1 (s03-configured-source-edge prior pin (s260-source-configuration))))
                            (partial (acl2::tp-get :partial sampled)) (wait (nth 5 (s03-saved-parser-and-counters prior)))
                            (length (len (acl2::tp-get :tape sampled)))))
           :in-theory (union-theories '((:e bitp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
