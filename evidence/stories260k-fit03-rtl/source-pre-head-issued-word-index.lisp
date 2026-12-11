(in-package "SV")
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund s03-observed-argument-word-at-index (arg words op pre)
  (if (< (nfix arg) (len words))
      (s260-pin-word (nth arg words) 64 t)
    (case op
      (:embed (s260-pin-word (s260-core-pin "weight_q" pre) 10 t))
      (:lut (s260-pin-word (s260-core-pin "exp_value" pre) 31 nil))
      (otherwise :unobserved))))

(defund s03-reference-argument-pair-p (arg)
  (and (consp arg) (consp (cdr arg)) (not (cddr arg))))

(defun-sk s03-each-numbered-issued-argument-matches-p (args words op pre)
  (forall (arg)
    (implies (and (natp arg) (< arg (len args)))
      (and (s03-reference-argument-pair-p (nth arg args))
           (equal (cadr (nth arg args)) (s03-observed-argument-word-at-index arg words op pre))))))

(local (defthmd s03-advancing-the-word-index-agrees-with-consuming-one-direct-word
  (implies (natp arg)
    (equal (s03-observed-argument-word-at-index (1+ arg) words op pre)
           (s03-observed-argument-word-at-index arg (cdr words) op pre)))
  :hints (("Goal" :cases ((consp words))
           :in-theory (enable s03-observed-argument-word-at-index nth len natp)
           :do-not-induct t))))

(local (defthmd s03-numbered-issue-agreement-is-preserved-by-consuming-the-head-pair
  (implies (and (consp args) (s03-each-numbered-issued-argument-matches-p args words op pre))
    (s03-each-numbered-issued-argument-matches-p (cdr args) (cdr words) op pre))
  :hints (("Goal"
           :expand ((s03-each-numbered-issued-argument-matches-p (cdr args) (cdr words) op pre))
           :use ((:instance s03-each-numbered-issued-argument-matches-p-necc
                            (arg (1+ (s03-each-numbered-issued-argument-matches-p-witness
                                      (cdr args) (cdr words) op pre))))
                 (:instance s03-advancing-the-word-index-agrees-with-consuming-one-direct-word
                            (arg (s03-each-numbered-issued-argument-matches-p-witness
                                   (cdr args) (cdr words) op pre))))
           :in-theory (enable nth len natp)
           :do-not-induct t))))

(local (defun s03-consume-numbered-argument-pairs (args words)
  (if (endp args) words
    (s03-consume-numbered-argument-pairs (cdr args) (cdr words)))))

(defthmd s03-numbered-observed-word-agreement-covers-the-complete-issued-argument-list
  (implies (and (true-listp args) (s03-each-numbered-issued-argument-matches-p args words op pre))
    (s03-issued-word-matches-each-reference-argument-p args words op pre))
  :hints (("Goal"
           :induct (s03-consume-numbered-argument-pairs args words)
           :in-theory (e/d (s03-issued-word-matches-each-reference-argument-p
                            s03-consume-numbered-argument-pairs
                            s03-observed-argument-word-at-index s03-reference-argument-pair-p
                            nth len true-listp endp)
                           (s03-each-numbered-issued-argument-matches-p
                            s03-each-numbered-issued-argument-matches-p-necc s260-pin-word))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance s03-each-numbered-issued-argument-matches-p-necc (arg 0))
                 s03-numbered-issue-agreement-is-preserved-by-consuming-the-head-pair))))

(defthmd s03-in-range-observer-words-come-directly-from-the-measured-operand-vector
  (implies (and (natp arg) (natp arity) (< arg arity))
    (equal (s03-observed-argument-word-at-index arg (take arity words) op pre)
           (s260-pin-word (nth arg words) 64 t)))
  :hints (("Goal" :in-theory (e/d (s03-observed-argument-word-at-index acl2::nth-of-take)
                                 (s260-pin-word))
           :do-not-induct t)))
