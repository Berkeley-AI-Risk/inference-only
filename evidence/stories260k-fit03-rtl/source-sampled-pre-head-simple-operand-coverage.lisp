(in-package "SV")
(include-book "source-sampled-pre-head-scalar-fetch-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-ordinary-issue-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-simple-issue-argument-count (op)
  (case op
    ((:copy :abs :sat) 1)
    ((:add :sub :max) 2)
    (:sign-select 3)
    (otherwise 0)))

(defund s03-simple-issue-operand-supported-p (operand)
  (or (integerp operand)
      (and (consp operand)
           (or (s03-ordinary-reference-bank-row (car operand))
               (and (s03-scalar-bank-row (car operand)) (not (cdr operand)))))))

(local (defthmd s03-the-simple-issue-count-is-natural
  (natp (s03-simple-issue-argument-count op))
  :hints (("Goal" :in-theory (enable s03-simple-issue-argument-count)))))

(local (defun s03-the-required-simple-operands-are-supported-p (count args)
  (if (zp count) t
    (and (consp args)
         (s03-simple-issue-operand-supported-p (car args))
         (s03-the-required-simple-operands-are-supported-p (1- count) (cdr args))))))

(local (defund s03-simple-instruction-intake-is-checked-p (pc)
  (let* ((instruction (nth pc *s14-pc-insns*))
         (count (s03-simple-issue-argument-count (car instruction))))
    (or (equal pc 0)
        (s03-the-required-simple-operands-are-supported-p count (cddr instruction))))))

(local (defun s03-bounded-simple-instruction-intake-is-checked-p (count)
  (if (zp count) t
    (and (s03-simple-instruction-intake-is-checked-p (1- count))
         (s03-bounded-simple-instruction-intake-is-checked-p (1- count))))))

(local (defthmd s03-the-fitted-pre-head-table-checks-all-ordinary-simple-instruction-issue-sources
  (s03-bounded-simple-instruction-intake-is-checked-p 98)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-bounded-simple-instruction-intake-is-checked-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-simple-intake-covers-each-instruction-within-its-bound
  (implies (and (natp pc) (< pc (nfix count))
                (s03-bounded-simple-instruction-intake-is-checked-p count))
    (s03-simple-instruction-intake-is-checked-p pc))
  :hints (("Goal"
           :induct (s03-bounded-simple-instruction-intake-is-checked-p count)
           :in-theory (e/d (s03-bounded-simple-instruction-intake-is-checked-p)
                           (s03-simple-instruction-intake-is-checked-p))))))

(local (defun s03-follow-the-required-index-and-operand-count (arg count args)
  (if (or (zp arg) (zp count) (endp args)) nil
    (s03-follow-the-required-index-and-operand-count (1- arg) (1- count) (cdr args)))))

(local (defthmd s03-a-numbered-required-simple-operand-is-present-and-supported
  (implies (and (natp arg) (< arg (nfix count))
                (s03-the-required-simple-operands-are-supported-p count args))
    (and (< arg (len args)) (s03-simple-issue-operand-supported-p (nth arg args))))
  :hints (("Goal"
           :induct (s03-follow-the-required-index-and-operand-count arg count args)
           :in-theory (e/d (nth len s03-the-required-simple-operands-are-supported-p)
                           (s03-simple-issue-operand-supported-p))))))

; PC 0 is the separately checked tape intake. These are all simple sites
; after that opening clock through the final normalization instruction.
(defthmd s03-every-fitted-pre-head-simple-issue-operand-after-the-tape-intake-has-a-checked-source
  (b* ((instruction (nth pc *s14-pc-insns*))
       (args (cddr instruction)))
    (implies (and (posp pc) (< pc 98) (natp arg)
                  (< arg (s03-simple-issue-argument-count (car instruction))))
      (and (< arg (len args))
           (s03-simple-issue-operand-supported-p (nth arg args)))))
  :hints (("Goal"
           :use (s03-the-fitted-pre-head-table-checks-all-ordinary-simple-instruction-issue-sources
                 (:instance s03-the-simple-issue-count-is-natural (op (car (nth pc *s14-pc-insns*))))
                 (:instance s03-the-checked-simple-intake-covers-each-instruction-within-its-bound
                            (count 98))
                 (:instance s03-a-numbered-required-simple-operand-is-present-and-supported
                            (count (s03-simple-issue-argument-count (car (nth pc *s14-pc-insns*))))
                            (args (cddr (nth pc *s14-pc-insns*)))))
           :in-theory (union-theories '(s03-simple-instruction-intake-is-checked-p posp natp nfix
                                        (:e nfix) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
