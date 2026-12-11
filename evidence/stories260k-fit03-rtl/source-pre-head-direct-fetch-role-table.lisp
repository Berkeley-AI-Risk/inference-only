(in-package "SV")
(include-book "source-pre-head-local-fetch-inventory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-rotary-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-direct-fetch-nonlocal-roles (pc)
  (append (if (equal pc 43) '(:kc) nil)
          (if (equal pc 51) '(:vc) nil)
          (if (equal pc 0) '(:tape) nil)
          (if (member-equal pc '(6 11 15 19 54 63 68 72 85 94)) '(:weights) nil)
          (if (s03-rotary-site-operand pc) '(:rotary) nil)))

(defund s03-direct-fetch-bank-inventory (pc)
  (let ((operands (cddr (nth pc *s14-pc-insns*))))
    (append (s03-requested-local-fetch-roles *s14-model-banks* operands)
            (s03-direct-fetch-nonlocal-roles pc))))

(local (defund s03-a-numbered-fetch-inventory-agrees-with-the-direct-templates-p (pc)
  (let* ((direct (s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*))))
         (bank-names (s03-direct-fetch-bank-inventory pc)))
    (and (no-duplicatesp-equal bank-names)
         (subsetp-equal bank-names direct)
         (subsetp-equal (remove-equal :immediate direct) bank-names)
         (not (member-equal :immediate bank-names))
         (not (member-equal :unobserved-enable bank-names))))))

(local (defun s03-all-numbered-direct-fetch-inventories-agree-p (count)
  (if (zp count) t
    (and (s03-a-numbered-fetch-inventory-agrees-with-the-direct-templates-p (1- count))
         (s03-all-numbered-direct-fetch-inventories-agree-p (1- count))))))

(local (defthmd s03-the-direct-fetch-inventory-table-is-checked-through-the-pre-head-pcs
  (s03-all-numbered-direct-fetch-inventories-agree-p 98)
  :hints (("Goal" :in-theory (union-theories '((:e s03-all-numbered-direct-fetch-inventories-agree-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-inventory-table-covers-each-numbered-pre-head-pc
  (implies (and (natp pc) (< pc (nfix count)) (s03-all-numbered-direct-fetch-inventories-agree-p count))
    (s03-a-numbered-fetch-inventory-agrees-with-the-direct-templates-p pc))
  :hints (("Goal" :induct (s03-all-numbered-direct-fetch-inventories-agree-p count)
           :in-theory (e/d (s03-all-numbered-direct-fetch-inventories-agree-p)
                           (s03-a-numbered-fetch-inventory-agrees-with-the-direct-templates-p))
           :do-not '(generalize eliminate-destructors)))))

(defthmd s03-each-pre-head-fetch-inventory-has-exactly-the-distinct-direct-memory-roles
  (let* ((roles (s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*))))
         (bank-names (s03-direct-fetch-bank-inventory pc)))
    (implies (and (natp pc) (< pc 98))
      (and (no-duplicatesp-equal bank-names)
           (subsetp-equal bank-names roles)
           (subsetp-equal (remove-equal :immediate roles) bank-names)
           (not (member-equal :immediate bank-names))
           (not (member-equal :unobserved-enable bank-names)))))
  :hints (("Goal"
           :use (s03-the-direct-fetch-inventory-table-is-checked-through-the-pre-head-pcs
                 (:instance s03-the-checked-inventory-table-covers-each-numbered-pre-head-pc (count 98)))
           :in-theory (union-theories '(s03-a-numbered-fetch-inventory-agrees-with-the-direct-templates-p (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
