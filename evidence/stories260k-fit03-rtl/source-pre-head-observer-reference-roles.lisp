(in-package "SV")
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observer" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-reference-template-read-roles (templates)
  (if (endp templates) nil
    (cons (if (consp (car templates))
              (s14-read-bank (car templates))
            :immediate)
          (s03-reference-template-read-roles (cdr templates)))))

(defund s03-reference-instruction-read-roles (instruction)
  (append (s03-reference-template-read-roles (cddr instruction))
          (case (car instruction)
            (:embed '(:weights))
            (:lut '(:exp))
            (otherwise nil))))

(local (defund s03-fit03-observer-role-row-agrees-p (pc)
  (let ((instruction (nth pc *s14-pc-insns*)))
    (and (equal (nth pc *s260-mux-roles*)
                (list (car instruction) (s03-reference-instruction-read-roles instruction)))
         (equal (s260-operation-arity (car instruction)) (len (cddr instruction)))))))

(local (defun s03-check-fit03-observer-role-rows (count)
  (if (zp count) t
    (and (s03-fit03-observer-role-row-agrees-p (1- count))
         (s03-check-fit03-observer-role-rows (1- count))))))

(local (defthmd s03-a-checked-observer-role-table-includes-the-smaller-sites
  (implies (and (natp pc) (< pc (nfix count)) (s03-check-fit03-observer-role-rows count))
    (s03-fit03-observer-role-row-agrees-p pc))
  :hints (("Goal"
           :induct (s03-check-fit03-observer-role-rows count)
           :in-theory (enable s03-check-fit03-observer-role-rows)))))

(defthmd s03-the-fitted-pre-head-observer-uses-the-reference-order-and-direct-operand-count
  (b* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98))
      (and (equal (nth pc *s260-mux-roles*)
                  (list (caar decoded) (s03-reference-instruction-read-roles (car decoded))))
           (equal (s260-operation-arity (caar decoded)) (len (cddar decoded))))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-observer-role-table-includes-the-smaller-sites (count 98))
                 s03-the-selected-pre-head-template-has-the-numbered-site-arguments)
           :in-theory (union-theories '((:e s03-check-fit03-observer-role-rows) (:e nfix)
                                        s03-fit03-observer-role-row-agrees-p)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
