(in-package "SV")
(include-book "source-sampler-active-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-core-busy"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-preterminal-sampler-controls-cut-matches-the-compiled-service
  (s03-pre-probe-cut-p *s03-sampler-done-cut-keys* *s03-sampler-pre-source-paths*
                       '("done" "sample_busy") *s03-done-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-sampler-write-interlock-cut-matches-the-compiled-service
  (s03-pre-probe-cut-p *s03-busy-tape-write-inputs* *s03-busy-tape-write-inputs*
                       '("append_ok" ("tape_ram" . "CEA")) *s03-busy-tape-write-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-active-sampler-without-done-specializes-tape-write-enables-to-zero
  (equal (s260-specialize-expressions *s03-busy-tape-write-expressions* '(("sample_busy" . 1) ("done" . 0)))
         '(0 0))
  :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions)) (theory 'minimal-theory))))))

(local (defthmd s03-preterminal-sampler-tape-interlock-assignment-denotes-the-observed-busy-and-done
  (let ((inputs (pairlis$ *s03-busy-tape-write-inputs* (s03-measured-paths *s03-busy-tape-write-inputs* pre))))
    (implies (equal (s03-measured-paths '("done" "sample_busy") pre) '(0 1))
      (s260-binding-agrees-p '(("sample_busy" . 1) ("done" . 0)) inputs)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths pairlis$ svex-env-lookup-of-cons-split
                                   s260-binding-agrees-p 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                                  (svex-env-lookup))))))

(defthm stories260k-fit03-a-measured-active-sampler-without-completion-blocks-append-and-the-physical-tape-write
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-measured-paths '("done" "sample_busy") pre) '(0 1))
      (equal (s03-measured-paths '("append_ok" ("tape_ram" . "CEA")) pre) '(0 0))))
  :hints (("Goal"
           :use (s03-the-sampler-write-interlock-cut-matches-the-compiled-service
                 (:instance s03-preterminal-sampler-tape-interlock-assignment-denotes-the-observed-busy-and-done
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-busy-tape-write-inputs*) (inputs *s03-busy-tape-write-inputs*)
                            (outputs '("append_ok" ("tape_ram" . "CEA"))) (expressions *s03-busy-tape-write-expressions*))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-busy-tape-write-expressions*) (bindings '(("sample_busy" . 1) ("done" . 0)))
                            (env (pairlis$ *s03-busy-tape-write-inputs*
                                          (s03-measured-paths *s03-busy-tape-write-inputs* (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-the-active-sampler-without-done-specializes-tape-write-enables-to-zero
                                        (:e svexlist-eval) (:e svex-kind) (:e svex-quote->val)
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-the-physical-tape-write-is-disabled-on-a-released-defined-preterminal-sampler-phase
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       (saved (s03-service-sampler-state prior))
       (phase (car saved)) (row (cadr saved)))
    (implies (and (unsigned-byte-p 4 phase) (not (equal phase 0))
                  (unsigned-byte-p 9 row) (not (and (equal phase 9) (equal row 511)))
                  (equal (svex-env-lookup "rst_n" pre) 1) (equal (svex-env-lookup "clear" pre) 0))
      (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre)) 0)))
  :hints (("Goal"
           :use (s03-the-preterminal-sampler-controls-cut-matches-the-compiled-service
                 s03-the-measured-phase-and-row-read-the-first-two-saved-sampler-words
                 (:instance stories260k-fit03-source-done-is-exactly-the-live-terminal-crossing
                            (rst 1) (clear 0) (phase (car (s03-service-sampler-state prior)))
                            (row (cadr (s03-service-sampler-state prior))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-sampler-done-cut-keys*) (inputs *s03-sampler-pre-source-paths*)
                            (outputs '("done" "sample_busy")) (expressions *s03-done-equations*))
                 (:instance stories260k-fit03-a-measured-active-sampler-without-completion-blocks-append-and-the-physical-tape-write
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (e/d (s03-measured-paths pairlis$ svex-env-lookup-of-cons-split s03-measured-tape-primitive-inputs
                            s14-old-pin take)
                           (svex-env-lookup s03-work-edge s03-source-edge-environment mv-nth))
           :do-not-induct t))
  :rule-classes nil)
