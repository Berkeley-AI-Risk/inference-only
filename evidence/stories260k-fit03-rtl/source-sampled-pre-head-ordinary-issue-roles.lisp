(in-package "SV")
(include-book "source-pre-head-observer-reference-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-fetch-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defun s03-indexed-site-checks (count)
  (if (zp count) t
    (let* ((pc (1- count))
           (op (car (nth pc *s14-pc-insns*))))
      (and (iff (member-equal op '(:embed :lut)) (member-equal pc '(1 48 76)))
           (s03-indexed-site-checks pc))))))

(local (defthmd s03-the-pre-head-site-table-checks-every-indexed-lookup
  (s03-indexed-site-checks 98)
  :hints (("Goal" :in-theory (union-theories '((:e s03-indexed-site-checks)) (theory 'minimal-theory))))))

(local (defthmd s03-each-ordinary-site-is-outside-the-indexed-lookup-operations
  (implies (and (s03-indexed-site-checks count) (natp pc) (< pc (nfix count))
                (not (member-equal pc '(1 48 76))))
    (not (member-equal (car (nth pc *s14-pc-insns*)) '(:embed :lut))))
  :hints (("Goal" :induct (s03-indexed-site-checks count)
           :in-theory (e/d (s03-indexed-site-checks) (nth))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-appending-no-indexed-roles-keeps-the-direct-template-roles
  (equal (append (s03-reference-template-read-roles operands) nil)
         (s03-reference-template-read-roles operands))
  :hints (("Goal" :induct (len operands)
           :in-theory (e/d (s03-reference-template-read-roles binary-append) (s14-read-bank))))))

(local (defthmd s03-the-ordinary-read-role-list-has-no-indexed-suffix
  (implies (not (member-equal (car template) '(:embed :lut)))
    (equal (s03-reference-instruction-read-roles template)
           (s03-reference-template-read-roles (cddr template))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-instruction-read-roles member-equal
                                        s03-appending-no-indexed-roles-keeps-the-direct-template-roles
                                        (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-an-ordinary-pre-head-instruction-uses-all-and-only-the-direct-fetch-operands
  (let* ((template (nth pc *s14-pc-insns*))
         (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (natp pc) (< pc 98) (not (member-equal pc '(1 48 76)))
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                  (consp (acl2::tp-get :plan sampled)))
      (and (equal (cadr (nth pc *s260-mux-roles*))
                  (s03-reference-template-read-roles (cddr template)))
           (equal (s03-sampled-direct-fetch-arguments tx) (cadr tx)))))
  :hints (("Goal"
           :use (s03-the-pre-head-site-table-checks-every-indexed-lookup
                 (:instance s03-each-ordinary-site-is-outside-the-indexed-lookup-operations (count 98))
                 s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 s03-the-fitted-pre-head-observer-uses-the-reference-order-and-direct-operand-count
                 (:instance s03-the-ordinary-read-role-list-has-no-indexed-suffix
                            (template (car (acl2::s03-sampled-decoded-instruction sampled)))))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        s03-sampled-direct-fetch-arguments member-equal
                                        car-cons cdr-cons (:e equal) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
