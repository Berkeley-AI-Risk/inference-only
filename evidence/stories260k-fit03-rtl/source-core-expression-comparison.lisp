(in-package "SV")
(include-book "source-core-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "tools/flag" :dir :system))

(defun s03-core-small-variable-mask-p (masks budget)
  (if (endp masks) t
    (let ((mask (cdar masks)))
      (and (natp mask) (<= (integer-length mask) budget)
           (s03-core-small-variable-mask-p (cdr masks) (- budget (integer-length mask)))))))

(defund s03-bounded-core-leaf-miter-p (a b)
  (let* ((expressions (list a b))
         (masks (svexlist-variable-mask-alist expressions)))
    (and (<= (svexlist-opcount expressions) 1500)
         (s03-core-small-variable-mask-p masks 4096)
         (b* ((equalp (s03-core-probe-miters-pass-p (list a) (list b))))
           (clear-memoize-table 'svexlist->a4vecs-for-varlist)
           (clear-memoize-table 'svexlist-mask-alist-memo)
           (clear-memoize-table 'svexlist-variable-mask-alist)
           equalp))))

; Compare shared large operations by congruence. Only differing operators
; need a four-state miter. The comparison can also fail at a size cutoff.
(mutual-recursion
 (defun s03-composed-core-terms-match-p (a b)
   (declare (xargs :measure (svex-count a)))
   (or (equal a b)
       (and (eq (svex-kind a) :call) (eq (svex-kind b) :call)
            (equal (svex-call->fn a) (svex-call->fn b))
            (s03-composed-core-term-lists-match-p (svex-call->args a) (svex-call->args b)))
       (s03-bounded-core-leaf-miter-p a b)))

 (defun s03-composed-core-term-lists-match-p (as bs)
   (declare (xargs :measure (svexlist-count as)))
   (if (endp as) (endp bs)
     (and (consp bs)
          (s03-composed-core-terms-match-p (car as) (car bs))
          (s03-composed-core-term-lists-match-p (cdr as) (cdr bs))))))

(local (defthm s03-a-single-successful-composed-core-miter-proves-equal-evaluations
  (implies (s03-bounded-core-leaf-miter-p a b)
    (equal (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :use ((:instance s03-core-probe-miters-denote (xs (list a)) (ys (list b))))
           :in-theory (union-theories '(s03-bounded-core-leaf-miter-p acl2::return-last svexlist-eval-of-cons svexlist-eval-nil cons-equal)
                                      (theory 'minimal-theory))))))

(local (flag::make-flag s03-composed-core-term-comparison-flag s03-composed-core-terms-match-p))

(defthm-s03-composed-core-term-comparison-flag
  (defthm s03-composed-core-term-comparison-denotes-equal-four-state-values
    (implies (s03-composed-core-terms-match-p a b)
      (equal (svex-eval a env) (svex-eval b env)))
    :flag s03-composed-core-terms-match-p
    :rule-classes nil)
  (defthm s03-composed-core-term-list-comparison-denotes-equal-four-state-values
    (implies (s03-composed-core-term-lists-match-p as bs)
      (equal (svexlist-eval as env) (svexlist-eval bs env)))
    :flag s03-composed-core-term-lists-match-p
    :rule-classes nil)
  :hints (("Goal"
           :in-theory (e/d (svex-eval-when-fncall svexlist-eval-of-cons)
                            (s03-bounded-core-leaf-miter-p s03-core-probe-miters-pass-p svex-eval svexlist-eval svex-count svexlist-count)))))
