(in-package "SV")
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun s03-skip-issue-recipes-to-the-numbered-operand (arg operands count)
  (if (or (zp arg) (endp operands) (zp count))
      nil
    (s03-skip-issue-recipes-to-the-numbered-operand (1- arg) (cdr operands) (1- count)))))

(local (defthmd s03-the-evaluated-argument-vector-starts-with-the-first-declared-operand
  (implies (and (not (zp count)) (consp operands))
    (equal (svexlist-eval (s14-expected-issue-args operands count) bindings)
           (cons (svex-eval (s14-operand-expression (car operands)) bindings)
                 (svexlist-eval (s14-expected-issue-args (cdr operands) (1- count)) bindings))))
  :hints (("Goal"
           :expand ((s14-expected-issue-args operands count))
           :in-theory (union-theories '(svexlist-eval-of-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-numbered-slot-of-the-evaluated-argument-vector-is-its-template-value
  (implies (and (natp arg) (< arg (nfix count)) (< arg (len operands)))
    (equal (nth arg (svexlist-eval (s14-expected-issue-args operands count) bindings))
           (svex-eval (s14-operand-expression (nth arg operands)) bindings)))
  :hints (("Goal"
           :induct (s03-skip-issue-recipes-to-the-numbered-operand arg operands count)
           :in-theory (e/d (nth s03-the-evaluated-argument-vector-starts-with-the-first-declared-operand)
                           (s14-expected-issue-args s14-operand-expression svex-eval svexlist-eval
                            consp-of-svexlist-eval svexlist-eval-under-iff
                            svexlist-unquote-correct))))))

(defthmd s03-the-measured-numbered-pre-head-issue-word-evaluates-its-own-operand-template
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (pc (s03-head-contact "pc" pre))
       (operands (cddr (nth pc *s14-pc-insns*))))
    (implies (and (natp pc) (< pc 98) (natp arg) (< arg 4) (< arg (len operands)))
      (equal (nth arg (s03-measured-paths (s260-operand-outputs) pre))
             (svex-eval (s14-operand-expression (nth arg operands)) (s03-pre-head-operand-bindings pre)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                 (:instance s03-the-numbered-slot-of-the-evaluated-argument-vector-is-its-template-value
                            (operands (cddr (nth (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))) *s14-pc-insns*)))
                            (bindings (s03-pre-head-operand-bindings (mv-nth 1 (s03-work-edge env))))
                            (count 4)))
           :in-theory (union-theories '(s260-instruction-arguments (:e nfix)) (theory 'minimal-theory))
           :do-not-induct t)))
