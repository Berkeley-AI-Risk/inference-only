(in-package "SV")
(include-book "source-sample-response-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defconst *s03-clear-packet-equation* (nth 1 *s03-packet-equations*))

(local (defthmd s03-the-compiled-clear-expression-reads-no-completion-or-winner-contact
  (and (not (member-equal "done" (svex-vars *s03-clear-packet-equation*)))
       (not (member-equal "winner" (svex-vars *s03-clear-packet-equation*))))
  :hints (("Goal"
           :in-theory (union-theories '((:e svex-vars) (:e member-equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-clear-member-of-packet-evaluation-is-the-clear-expression
  (equal (nth 1 (svexlist-eval *s03-packet-equations* env))
         (svex-eval *s03-clear-packet-equation* env))
  :hints (("Goal"
           :in-theory (union-theories '(nth svexlist-eval-of-cons car-cons cdr-cons
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(defthmd stories260k-fit03-the-compiled-clear-decoder-ignores-both-the-done-and-winner-four-state-words
  (let ((header (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy)))
    (equal (nth 1 (s03-packet-observed-control-values (append header (list done winner))))
           (nth 1 (s03-packet-observed-control-values (append header '(0 0))))))
  :hints (("Goal"
           :use (s03-the-compiled-clear-expression-reads-no-completion-or-winner-contact
                 (:instance svex-eval-when-envs-agree
                            (x *s03-clear-packet-equation*)
                            (env1 (pairlis$ *s03-packet-inputs*
                                     (list rst valid sending index opcode lo hi crc rx wait length
                                           core-busy sampler-busy done winner)))
                            (env2 (pairlis$ *s03-packet-inputs*
                                     (list rst valid sending index opcode lo hi crc rx wait length
                                           core-busy sampler-busy 0 0)))))
           :in-theory (e/d (s03-packet-observed-control-values
                            s03-the-clear-member-of-packet-evaluation-is-the-clear-expression
                            svex-envs-agree-by-witness svex-env-lookup-of-cons-split
                            pairlis$ append (:e svar-p) (:e svarlist-fix) (:e svar-fix))
                           (svex-vars svexlist-eval svex-eval svex-env-lookup))
           :do-not-induct t)))
