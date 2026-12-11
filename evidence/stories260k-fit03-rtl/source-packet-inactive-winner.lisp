(in-package "SV")
(include-book "source-sample-response-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defund s03-packet-equations-with-completion-disabled ()
  (svexlist-rewrite-top (svexlist-compose *s03-packet-equations* '(("done" . 0)))))

(local (defthmd s03-the-specialized-packet-equations-have-no-winner-input
  (not (member-equal "winner" (svexlist-vars (s03-packet-equations-with-completion-disabled))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-packet-equations-with-completion-disabled)
                                        (:e member-equal) (:e svexlist-vars))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-packet-specialization-closes-the-irregular-completion-input
  (equal (svexlist-eval (s03-packet-equations-with-completion-disabled) env)
         (svexlist-eval *s03-packet-equations* (acons "done" 0 env)))
  :hints (("Goal"
           :use ((:instance svexlist-eval-of-svexlist-compose (x *s03-packet-equations*) (a '(("done" . 0)))))
           :in-theory (union-theories '(s03-packet-equations-with-completion-disabled svexlist-rewrite-top-correct
                                        svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                        binary-append acons car-cons cdr-cons (:e svar-p) (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-rebinding-the-existing-zero-done-word-keeps-the-packet-equation-values
  (implies (equal (svex-env-lookup "done" env) 0)
    (equal (svexlist-eval *s03-packet-equations* (acons "done" 0 env)) (svexlist-eval *s03-packet-equations* env)))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-packet-equations*) (env1 (acons "done" 0 env)) (env2 env)))
           :in-theory (e/d (svex-envs-agree-by-witness svex-env-lookup-of-cons-split acons
                            (:e svar-p) (:e svarlist-fix) (:e svar-fix))
                           (svexlist-vars svexlist-eval svex-env-lookup))))))

(local (defthmd s03-the-specialized-packet-cut-is-independent-of-all-four-state-winner-values
  (let ((inputs (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy 0)))
    (equal (svexlist-eval (s03-packet-equations-with-completion-disabled)
                         (pairlis$ *s03-packet-inputs* (append inputs (list old))))
           (svexlist-eval (s03-packet-equations-with-completion-disabled)
                         (pairlis$ *s03-packet-inputs* (append inputs (list new))))))
  :hints (("Goal"
           :use (s03-the-specialized-packet-equations-have-no-winner-input
                 (:instance svexlist-eval-when-envs-agree
                            (x (s03-packet-equations-with-completion-disabled))
                            (env1 (pairlis$ *s03-packet-inputs* (list rst valid sending index opcode lo hi crc rx wait length
                                                                     core-busy sampler-busy 0 old)))
                            (env2 (pairlis$ *s03-packet-inputs* (list rst valid sending index opcode lo hi crc rx wait length
                                                                     core-busy sampler-busy 0 new)))))
           :in-theory (e/d (svex-envs-agree-by-witness svex-env-lookup-of-cons-split
                            pairlis$ append (:e svar-p) (:e svarlist-fix) (:e svar-fix))
                           (svexlist-vars svexlist-eval svex-env-lookup s03-packet-equations-with-completion-disabled))))))

(defthm stories260k-fit03-the-observed-packet-control-cut-does-not-read-the-uncommitted-winner-when-done-is-low
  (equal (s03-packet-observed-control-values (list rst valid sending index opcode lo hi crc rx wait length
                                                  core-busy sampler-busy 0 winner))
         (s03-packet-observed-control-values (list rst valid sending index opcode lo hi crc rx wait length
                                                  core-busy sampler-busy 0 0)))
  :hints (("Goal"
           :use ((:instance s03-the-specialized-packet-cut-is-independent-of-all-four-state-winner-values (old winner) (new 0))
                 (:instance s03-the-packet-specialization-closes-the-irregular-completion-input
                            (env (pairlis$ *s03-packet-inputs* (list rst valid sending index opcode lo hi crc rx wait length
                                                                    core-busy sampler-busy 0 winner))))
                 (:instance s03-the-packet-specialization-closes-the-irregular-completion-input
                            (env (pairlis$ *s03-packet-inputs* (list rst valid sending index opcode lo hi crc rx wait length
                                                                    core-busy sampler-busy 0 0)))))
           :in-theory (e/d (s03-rebinding-the-existing-zero-done-word-keeps-the-packet-equation-values
                            s03-packet-observed-control-values svex-env-lookup-of-cons-split pairlis$ append)
                           (svexlist-eval svex-env-lookup s03-packet-equations-with-completion-disabled))))
  :rule-classes nil)
