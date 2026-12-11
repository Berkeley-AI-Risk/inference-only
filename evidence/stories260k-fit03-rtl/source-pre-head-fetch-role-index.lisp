(in-package "SV")
(include-book "source-pre-head-fetch-reference-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-role-reports-its-reference-argument-p (role argument rows)
  (if (eq role :immediate)
      (and (eq (car argument) :immediate) (not (assoc-eq :immediate rows)))
    (and (consp (car argument))
         (not (eq role :unobserved-enable))
         (equal (assoc-eq role rows) (list role (car argument) (cadr argument))))))

(defun-sk s03-each-numbered-fetch-role-reports-its-argument-p (roles args rows)
  (forall index
    (implies (and (natp index) (< index (len roles)))
      (s03-role-reports-its-reference-argument-p (nth index roles) (nth index args) rows))))

(local (defthmd s03-numbered-value-and-role-agreement-persists-after-skipping-the-first-operand
  (implies (and (consp roles) (s03-each-numbered-fetch-role-reports-its-argument-p roles args rows))
    (s03-each-numbered-fetch-role-reports-its-argument-p (cdr roles) (cdr args) rows))
  :hints (("Goal"
           :expand ((s03-each-numbered-fetch-role-reports-its-argument-p (cdr roles) (cdr args) rows))
           :use ((:instance s03-each-numbered-fetch-role-reports-its-argument-p-necc
                            (index (1+ (s03-each-numbered-fetch-role-reports-its-argument-p-witness
                                        (cdr roles) (cdr args) rows)))))
           :in-theory (e/d (nth len natp)
                           (s03-role-reports-its-reference-argument-p
                            s03-each-numbered-fetch-role-reports-its-argument-p-necc))
           :do-not-induct t))))

(local (defun s03-consume-the-numbered-fetch-role-and-argument (roles args)
  (if (endp roles) args
    (s03-consume-the-numbered-fetch-role-and-argument (cdr roles) (cdr args)))))

(defthmd s03-numbered-fetch-role-agreement-establishes-agreement-for-the-complete-argument-list
  (implies (and (equal (len roles) (len args))
                (s03-each-numbered-fetch-role-reports-its-argument-p roles args rows))
    (s03-operand-roles-read-their-numbered-reference-arguments-p roles args rows))
  :hints (("Goal"
           :induct (s03-consume-the-numbered-fetch-role-and-argument roles args)
           :in-theory (e/d (s03-consume-the-numbered-fetch-role-and-argument
                            s03-operand-roles-read-their-numbered-reference-arguments-p
                            s03-role-reports-its-reference-argument-p nth len endp)
                           (assoc-equal s03-each-numbered-fetch-role-reports-its-argument-p
                            s03-each-numbered-fetch-role-reports-its-argument-p-necc))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance s03-each-numbered-fetch-role-reports-its-argument-p-necc (index 0))
                 s03-numbered-value-and-role-agreement-persists-after-skipping-the-first-operand))))
