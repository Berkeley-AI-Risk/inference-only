(in-package "SV")
(include-book "source-terminal-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-busy-tape-write-inputs*
  '("core_busy" "sample_busy" "normal" "opcode" "argument" "length" "done"))

(defconst *s03-busy-tape-write-expressions*
  (let* ((ports (s14-symbolic-wires *s03-busy-tape-write-inputs*))
         (drivers (s03-settle-service-drivers '(("busy" 1) ("append_ok" 1)) ports))
         (write (svexlist-compose (list (car *s03-terminal-tape-cut-expressions*)) drivers)))
    (append (s14-rhs-list '(("append_ok" 1)) drivers) (svexlist-rewrite-top write))))

(local (defthmd s03-the-busy-tape-write-cut-matches-the-compiled-service-and-tape-pin
  (s03-pre-probe-cut-p *s03-busy-tape-write-inputs* *s03-busy-tape-write-inputs*
                       '("append_ok" ("tape_ram" . "CEA")) *s03-busy-tape-write-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-a-busy-core-and-no-sampler-completion-specialize-both-tape-gates-to-zero
  (equal (s260-specialize-expressions *s03-busy-tape-write-expressions* '(("core_busy" . 1) ("done" . 0)))
         '(0 0))
  :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions)) (theory 'minimal-theory))))))

(local (defthmd s03-the-tape-cut-assignments-are-the-observed-core-busy-and-sampler-done-values
  (let ((inputs (pairlis$ *s03-busy-tape-write-inputs* (s03-measured-paths *s03-busy-tape-write-inputs* pre))))
    (implies (and (equal (svex-env-lookup "core_busy" pre) 1) (equal (svex-env-lookup "done" pre) 0))
      (s260-binding-agrees-p '(("core_busy" . 1) ("done" . 0)) inputs)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths pairlis$ svex-env-lookup-of-cons-split
                            s260-binding-agrees-p 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                           (svex-env-lookup))))))

(defthm stories260k-fit03-a-measured-busy-core-without-sampler-completion-blocks-append-and-the-tape-write
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (svex-env-lookup "core_busy" pre) 1) (equal (svex-env-lookup "done" pre) 0))
      (equal (s03-measured-paths '("append_ok" ("tape_ram" . "CEA")) pre) '(0 0))))
  :hints (("Goal"
           :use (s03-the-busy-tape-write-cut-matches-the-compiled-service-and-tape-pin
                 (:instance s03-the-tape-cut-assignments-are-the-observed-core-busy-and-sampler-done-values
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-busy-tape-write-inputs*) (inputs *s03-busy-tape-write-inputs*)
                            (outputs '("append_ok" ("tape_ram" . "CEA"))) (expressions *s03-busy-tape-write-expressions*))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-busy-tape-write-expressions*) (bindings '(("core_busy" . 1) ("done" . 0)))
                            (env (pairlis$ *s03-busy-tape-write-inputs*
                                          (s03-measured-paths *s03-busy-tape-write-inputs* (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-a-busy-core-and-no-sampler-completion-specialize-both-tape-gates-to-zero
                                        (:e svexlist-eval) (:e svex-kind) (:e svex-quote->val)
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
