(in-package "SV")
(include-book "source-pre-head-scalar-reference-keys"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-issue-flat-destination"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-sampled-transaction-writes-its-decoded-address
  (let ((decoded (acl2::s03-sampled-decoded-instruction sampled)))
    (equal (nth 2 (acl2::s03-sampled-decoded-transaction rom sampled))
           (acl2::tp-address (cadar decoded) (cadr decoded))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defun s03-check-the-pre-head-destination-banks (count)
  (if (zp count) t
    (and (assoc-equal (caadr (nth (1- count) *s14-pc-insns*)) *s14-model-banks*)
         (s03-check-the-pre-head-destination-banks (1- count))))))

(local (defthmd s03-checking-the-pre-head-bank-inventory-covers-each-program-destination
  (implies (and (natp pc) (< pc (nfix count)) (s03-check-the-pre-head-destination-banks count))
    (member-equal (caadr (nth pc *s14-pc-insns*)) (strip-cars *s14-model-banks*)))
  :hints (("Goal" :induct (s03-check-the-pre-head-destination-banks count)
           :in-theory (enable s03-check-the-pre-head-destination-banks)))))

(local (defthmd s03-resolving-the-reference-destination-retains-its-bank
  (equal (car (acl2::tp-address template indexes)) (car template))
  :hints (("Goal" :in-theory (enable acl2::tp-address)))))

(defthmd s03-a-reached-pre-head-sampled-write-uses-the-numbered-address-and-its-observer-bank
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (instruction (nth pc *s14-pc-insns*))
       (template (cadr instruction))
       (bank (car template))
       (dst (nth 2 (acl2::s03-sampled-decoded-transaction rom sampled)))
       (indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98))
      (and (equal dst (acl2::tp-address template indexes))
           (equal (car dst) bank)
           (member-equal bank (strip-cars *s14-model-banks*))
           (implies (s03-scalar-bank-row bank) (equal dst (list bank))))))
  :hints (("Goal"
           :use (s03-the-decoded-sampled-destination-is-the-numbered-site-destination
                 s03-a-sampled-transaction-writes-its-decoded-address
                 s03-a-sampled-pre-head-scalar-destination-has-no-array-index
                 (:instance s03-resolving-the-reference-destination-retains-its-bank
                            (template (cadr (nth pc *s14-pc-insns*)))
                            (indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
                 (:instance s03-checking-the-pre-head-bank-inventory-covers-each-program-destination (count 98)))
           :in-theory (union-theories '((:e s03-check-the-pre-head-destination-banks) (:e nfix) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
