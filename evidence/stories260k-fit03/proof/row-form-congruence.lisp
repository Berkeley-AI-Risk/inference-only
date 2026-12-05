(in-package "SV")
(include-book "native-public-rx" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

; Keep the large memory word out of SAT when both terms have the same
; memory operator. Only the unequal leaf cones need LRAT certificates.
(defun ts-row-form-leaves (fuel a b)
  (cond ((equal a b) nil)
        ((and (not (zp fuel))
              (eq (svex-kind a) :call) (eq (svex-kind b) :call)
              (equal (svex-call->fn a) (svex-call->fn b))
              (member-eq (svex-call->fn a) '(concat ?* partsel partinst rsh))
              (equal (len (svex-call->args a)) (len (svex-call->args b)))
              (<= (len (svex-call->args a)) 4))
         (let ((xs (svex-call->args a)) (ys (svex-call->args b)) (next (1- fuel)))
           (append (ts-row-form-leaves next (nth 0 xs) (nth 0 ys))
                   (ts-row-form-leaves next (nth 1 xs) (nth 1 ys))
                   (ts-row-form-leaves next (nth 2 xs) (nth 2 ys))
                   (ts-row-form-leaves next (nth 3 xs) (nth 3 ys)))))
        (t (list (cons a b)))))

(defun ts-row-form-leaves-match (leaves env)
  (if (endp leaves) t
    (and (equal (svex-eval (caar leaves) env) (svex-eval (cdar leaves) env))
         (ts-row-form-leaves-match (cdr leaves) env))))

(local (defthm ts-row-form-leaves-match-of-append
  (equal (ts-row-form-leaves-match (append a b) env)
         (and (ts-row-form-leaves-match a env) (ts-row-form-leaves-match b env)))
  :hints (("Goal" :induct (append a b) :in-theory (enable ts-row-form-leaves-match)))))

(local (defthmd ts-row-argument-values-identify-the-short-list
  (implies (and (equal (len xs) (len ys)) (<= (len xs) 4)
                (equal (svex-eval (nth 0 xs) env) (svex-eval (nth 0 ys) env))
                (equal (svex-eval (nth 1 xs) env) (svex-eval (nth 1 ys) env))
                (equal (svex-eval (nth 2 xs) env) (svex-eval (nth 2 ys) env))
                (equal (svex-eval (nth 3 xs) env) (svex-eval (nth 3 ys) env)))
           (equal (svexlist-eval xs env) (svexlist-eval ys env)))
  :hints (("Goal" :expand ((svexlist-eval xs env) (svexlist-eval ys env)
                            (svexlist-eval (cdr xs) env) (svexlist-eval (cdr ys) env)
                            (svexlist-eval (cddr xs) env) (svexlist-eval (cddr ys) env)
                            (svexlist-eval (cdddr xs) env) (svexlist-eval (cdddr ys) env)
                            (len xs) (len (cdr xs)) (len (cddr xs)) (len (cdddr xs)) (len (cddddr xs))
                            (len ys) (len (cdr ys)) (len (cddr ys)) (len (cdddr ys)) (len (cddddr ys)))
           :in-theory (e/d (len nth) (svexlist-eval svex-eval))
           :do-not-induct t))))

(defthmd ts-row-form-leaf-equalities-imply-form-equality
  (implies (ts-row-form-leaves-match (ts-row-form-leaves fuel a b) env)
           (equal (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :induct (ts-row-form-leaves fuel a b)
           :in-theory (e/d (ts-row-form-leaves ts-row-form-leaves-match)
                           (svex-eval svexlist-eval nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-row-argument-values-identify-the-short-list
                            (xs (svex-call->args a)) (ys (svex-call->args b))))
           :expand ((svex-eval a env) (svex-eval b env)))))

(defun ts-row-form-leaf-certificates (leaves)
  (declare (xargs :mode :program))
  (if (endp leaves) nil
    (cons (s14-public-proof-for-difference (s14-public-bit-difference (caar leaves) (cdar leaves)) nil)
          (ts-row-form-leaf-certificates (cdr leaves)))))

(defun ts-row-form-leaf-certificates-ok (leaves proofs)
  (if (endp leaves) (endp proofs)
    (and (consp proofs)
         (s14-snapshot-verified-proof (s14-public-bit-difference (caar leaves) (cdar leaves)) nil
                                      (car proofs))
         (ts-row-form-leaf-certificates-ok (cdr leaves) (cdr proofs)))))

(local (defthm ts-row-empty-masks-hold-on-every-environment
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))

(local (defthmd ts-row-leaf-certificates-entail-equality
  (implies (ts-row-form-leaf-certificates-ok leaves proofs)
           (ts-row-form-leaves-match leaves env))
  :hints (("Goal" :induct (ts-row-form-leaf-certificates-ok leaves proofs)
           :in-theory (union-theories '(ts-row-form-leaf-certificates-ok ts-row-form-leaves-match
                                        car-cons cdr-cons endp ts-row-empty-masks-hold-on-every-environment
                                        (:e svar-boolmasks-p)) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s14-public-verified-outputs-agree
                                           (lhs (caar leaves)) (rhs (cdar leaves))
                                           (masks nil) (proof (car proofs))))))))

(defthmd ts-row-form-certificates-entail-edge-equivalence
  (implies (ts-row-form-leaf-certificates-ok (ts-row-form-leaves fuel a b) proofs)
           (equal (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :use (ts-row-form-leaf-equalities-imply-form-equality
                        (:instance ts-row-leaf-certificates-entail-equality
                                   (leaves (ts-row-form-leaves fuel a b))))
           :in-theory (theory 'minimal-theory))))
