(in-package "SV")
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-addresses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-an-ordinary-argument-expression-sign-extends-its-mapped-physical-port
  (b* ((row (s03-ordinary-reference-bank-row (car operand)))
       (port (str::cat (car row) "_q"))
       (word (s03-head-contact port pre)))
    (implies row
      (equal (svex-eval (s14-operand-expression operand) (s03-pre-head-operand-bindings pre))
             (4vec-concat 64 (4vec-sign-ext (cadr row) word) 0))))
  :hints (("Goal"
           :in-theory (e/d (s03-ordinary-reference-bank-row assoc-equal s14-operand-expression s14-read-bank
                            s03-pre-head-operand-bindings s03-measured-paths s03-head-contact
                            (:e s260-operand-paths) (:e s260-operand-sources)
                            svex-eval svex-apply svex-env-lookup)
                           (s14-flat-address 4vec-concat 4vec-sign-ext))
           :do-not-induct t))))

(local (defun s03-follow-the-issue-argument-and-recipe-prefix (arg operands count)
  (if (or (zp arg) (endp operands) (zp count))
      nil
    (s03-follow-the-issue-argument-and-recipe-prefix (1- arg) (cdr operands) (1- count)))))

(local (defthm s03-the-first-required-argument-precedes-the-rest-of-the-evaluated-recipe
  (implies (and (not (zp count)) (consp operands))
    (equal (svexlist-eval (s14-expected-issue-args operands count) bindings)
           (cons (svex-eval (s14-operand-expression (car operands)) bindings)
                 (svexlist-eval (s14-expected-issue-args (cdr operands) (1- count)) bindings))))
  :hints (("Goal"
           :expand ((s14-expected-issue-args operands count))
           :in-theory (union-theories '(svexlist-eval-of-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-selecting-one-required-issue-argument-evaluates-its-own-recipe
  (implies (and (natp arg) (< arg (nfix count)) (< arg (len operands)))
    (equal (nth arg (svexlist-eval (s14-expected-issue-args operands count) bindings))
           (svex-eval (s14-operand-expression (nth arg operands)) bindings)))
  :hints (("Goal"
           :induct (s03-follow-the-issue-argument-and-recipe-prefix arg operands count)
           :in-theory (e/d (nth)
                           (s14-expected-issue-args s14-operand-expression svex-eval svexlist-eval
                            consp-of-svexlist-eval svexlist-eval-under-iff
                            svexlist-unquote-correct))))))

(local (defthmd s03-the-encoded-ordinary-fetch-word-sign-extends-to-the-reference-integer
  (implies (and (integerp width) (< 0 width) (signed-byte-p width word))
    (equal (4vec-concat 64 (4vec-sign-ext width (loghead width word)) 0)
           (loghead 64 word)))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec-sign-ext 4vec->upper 4vec->lower 4vec
                              2vec-p 2vec->val bitops::cancel-loghead-under-logext acl2::logext-identity)))))

(local (defthmd s03-an-ordinary-operand-bank-has-a-positive-physical-word-width
  (let ((row (s03-ordinary-reference-bank-row bank)))
    (implies row (and (integerp (cadr row)) (< 0 (cadr row)))))
  :hints (("Goal" :in-theory (enable s03-ordinary-reference-bank-row assoc-equal)))))

(defthm stories260k-fit03-an-ordinary-scratch-issue-argument-encodes-its-matching-signed-reference-word
  (b* (((mv & pre &) (s03-work-edge env))
       (pc (s03-head-contact "pc" pre))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (row (s03-ordinary-reference-bank-row (car (nth arg operands))))
       (port (str::cat (car row) "_q")))
    (implies (and (natp pc) (< pc 98) (natp arg) (< arg 4) (< arg (len operands))
                  row (signed-byte-p (cadr row) word)
                  (equal (s03-head-contact port pre) (loghead (cadr row) word)))
      (equal (nth arg (s03-measured-paths (s260-operand-outputs) pre))
             (loghead 64 word))))
  :hints (("Goal"
           :use (stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                 (:instance s03-selecting-one-required-issue-argument-evaluates-its-own-recipe
                            (count 4)
                            (operands (cddr (nth (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))) *s14-pc-insns*)))
                            (bindings (s03-pre-head-operand-bindings (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-an-ordinary-argument-expression-sign-extends-its-mapped-physical-port
                            (operand (nth arg (cddr (nth (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))) *s14-pc-insns*))))
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-an-ordinary-operand-bank-has-a-positive-physical-word-width
                            (bank (car (nth arg (cddr (nth (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))) *s14-pc-insns*))))))
                 (:instance s03-the-encoded-ordinary-fetch-word-sign-extends-to-the-reference-integer
                            (width (cadr (s03-ordinary-reference-bank-row
                                         (car (nth arg (cddr (nth (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env)))
                                                                  *s14-pc-insns*)))))))))
           :in-theory (union-theories '(s260-instruction-arguments (:e nfix) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
