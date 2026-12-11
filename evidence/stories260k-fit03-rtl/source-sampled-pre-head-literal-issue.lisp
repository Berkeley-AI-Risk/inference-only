(in-package "SV")
(include-book "source-pre-head-numbered-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defun s03-literal-operands-fit-the-word-p (operands)
  (or (endp operands)
      (and (implies (integerp (car operands)) (signed-byte-p 64 (car operands)))
           (s03-literal-operands-fit-the-word-p (cdr operands))))))

(local (defun s03-instructions-have-fitting-literal-operands-p (instructions)
  (or (endp instructions)
      (and (s03-literal-operands-fit-the-word-p (cddar instructions))
           (s03-instructions-have-fitting-literal-operands-p (cdr instructions))))))

(local (defthmd s03-the-complete-reference-table-has-fitting-literals
  (s03-instructions-have-fitting-literal-operands-p *s14-pc-insns*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-instructions-have-fitting-literal-operands-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-static-instruction-site-provides-its-literal-widths
  (implies (and (natp pc) (< pc (len instructions))
                (s03-instructions-have-fitting-literal-operands-p instructions))
    (s03-literal-operands-fit-the-word-p (cddr (nth pc instructions))))
  :hints (("Goal" :induct (nth pc instructions)
           :in-theory (e/d (nth len s03-instructions-have-fitting-literal-operands-p)
                           (s03-literal-operands-fit-the-word-p))))))

(local (defthmd s03-the-selected-literal-in-a-checked-list-is-signed-sixty-four
  (let ((word (nth arg operands)))
    (implies (and (natp arg) (< arg (len operands)) (integerp word)
                  (s03-literal-operands-fit-the-word-p operands))
      (signed-byte-p 64 word)))
  :hints (("Goal" :induct (nth arg operands)
           :in-theory (enable nth len s03-literal-operands-fit-the-word-p)))))

(local (defthmd s03-a-literal-template-evaluates-to-the-same-word-in-an-issue-cut-and-reference-environment
  (implies (integerp literal)
    (and (equal (svex-eval (s14-operand-expression literal) bindings) (loghead 64 literal))
         (equal (acl2::tp-index literal indexes) literal)))
  :hints (("Goal"
           :in-theory (enable s14-operand-expression svex-eval svex-kind svex-quote->val
                              4vec-fix acl2::tp-index)))))

(defthm stories260k-fit03-a-literal-operand-of-the-active-sampled-instruction-is-its-measured-issue-word
  (b* ((env (s03-source-edge-environment prior pin common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
       (literal (nth arg operands))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (natp arg) (< arg 4) (< arg (len operands)) (integerp literal))
      (and (equal (nth arg args) (list :immediate literal))
           (signed-byte-p 64 literal)
           (equal (nth arg (s03-measured-paths (s260-operand-outputs) pre)) (loghead 64 literal)))))
  :hints (("Goal"
           :use (s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 s03-the-complete-reference-table-has-fitting-literals
                 (:instance s03-the-static-instruction-site-provides-its-literal-widths
                            (instructions *s14-pc-insns*))
                 (:instance s03-the-selected-literal-in-a-checked-list-is-signed-sixty-four
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled))))
                 (:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::arg arg) (acl2::rom rom) (acl2::sampled sampled))
                 (:instance s03-the-measured-numbered-pre-head-issue-word-evaluates-its-own-operand-template
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance s03-a-literal-template-evaluates-to-the-same-word-in-an-issue-cut-and-reference-environment
                            (literal (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (bindings (s03-pre-head-operand-bindings
                                        (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p
                                        (:e len) nth car-cons cdr-cons (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
