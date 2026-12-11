(in-package "SV")
(include-book "source-sampler-active-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-saved-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-four-state-conjunction-with-zero-is-always-zero
  (and (equal (4vec-bitand x 0) 0) (equal (4vec-bitand 0 x) 0))
  :hints (("Goal" :in-theory (enable 4vec-bitand 3vec-bitand 4vec 2vec 2vec->val)))))

(local (defthmd s03-four-state-concat-to-zero-retains-a-defined-width-word
  (implies (and (posp n) (unsigned-byte-p n x))
    (equal (4vec-concat n x 0) x))
  :hints (("Goal"
           :in-theory (union-theories '(4vec-concat 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                                        acl2::posp acl2::ifix acl2::lifix acl2::loghead-identity
                                        (:forward-chaining acl2::unsigned-byte-p-forward)
                                        bitops::logapp-of-j-0 (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-four-state-equality-is-binary-on-defined-integers
  (implies (and (integerp x) (integerp y))
    (equal (4vec-== x y) (if (equal x y) -1 0)))
  :hints (("Goal"
           :in-theory (enable 4vec-== 3vec-== 3vec-fix 3vec-reduction-and 3vec-bitnot 3vec-bitxor
                              4vec 4vec->upper 4vec->lower 2vec bool->vec)
           :do-not-induct t))))

(local (defthmd s03-the-sampler-done-cut-is-zero-before-the-terminal-row
  (implies (and (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row)
                (not (and (equal phase 9) (equal row 511))))
    (equal (svex-eval (car *s03-done-equations*)
             (pairlis$ *s03-sampler-done-cut-keys* (list rst clear phase row)))
           0))
  :hints (("Goal"
           :in-theory (e/d (svex-eval svex-apply svex-env-lookup-of-cons-split
                            svar-p svar-fix pairlis$ 4vec-fix
                            s03-four-state-conjunction-with-zero-is-always-zero
                            s03-four-state-concat-to-zero-retains-a-defined-width-word
                            s03-four-state-equality-is-binary-on-defined-integers)
                           (4vec-bitand 4vec-bitnot 4vec-concat 4vec-== svex-env-lookup))
           :do-not-induct t))))

(local (defthm s03-two-nonterminal-sampler-register-projections-read-the-first-pair
  (equal (take 2 words) (list (car words) (cadr words)))
  :hints (("Goal" :in-theory (enable take)))))

(defthmd s03-the-preterminal-clock-reads-defined-sampler-controls-and-the-saved-core-busy-contact
  (b* (((mv & configured &) (s03-configured-source-edge prior pins common))
       (phase (car (s03-service-sampler-state prior)))
       (row (cadr (s03-service-sampler-state prior))))
    (implies (and (equal (car pins) 1) (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row)
                  (not (and (equal phase 9) (equal row 511))))
      (and (equal (s260-pin "rst_n" configured) 1)
           (equal (s260-pin "core_busy" configured) (car (s03-pre-head-saved-cursor prior)))
           (equal (s260-pin "sample_busy" configured) (if (equal phase 0) 0 1))
           (equal (s260-pin "done" configured) 0))))
  :hints (("Goal"
           :use (s03-the-work-clock-measures-the-binary-reset-input
                 s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 s03-the-measured-phase-and-row-read-the-first-two-saved-sampler-words
                 stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase
                 (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-sampler-done-cut-keys*) (inputs *s03-sampler-pre-source-paths*)
                            (outputs '("done" "sample_busy")) (expressions *s03-done-equations*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-sampler-done-cut-is-zero-before-the-terminal-row
                            (rst 1)
                            (clear (s260-pin "clear" (mv-nth 1 (s03-work-edge
                                                       (s03-source-edge-environment prior pins common)))))
                            (phase (car (s03-service-sampler-state prior)))
                            (row (cadr (s03-service-sampler-state prior))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "core_busy" "sample_busy" "done"))
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths s260-pin
                                        s03-two-nonterminal-sampler-register-projections-read-the-first-pair
                                        svexlist-eval-of-cons svexlist-eval-nil car-cons cdr-cons cons-equal
                                        (:e s03-pre-probe-cut-p) (:e s03-known-measured-paths-p)
                                        (:e svar) (:e endp) (:e bitp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
