(in-package "SV")
(include-book "source-pre-head-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun s03-scalar-templates-are-singleton-keys-p (templates)
  (if (endp templates) t
    (and (implies (s03-scalar-bank-row (caar templates))
                  (equal (car templates) (list (caar templates))))
         (s03-scalar-templates-are-singleton-keys-p (cdr templates))))))

(local (defun s03-instructions-use-singleton-scalar-keys-p (instructions)
  (if (endp instructions) t
    (and (s03-scalar-templates-are-singleton-keys-p (cdar instructions))
         (s03-instructions-use-singleton-scalar-keys-p (cdr instructions))))))

(local (defthmd s03-the-checked-source-table-uses-singleton-scalar-keys
  (s03-instructions-use-singleton-scalar-keys-p *s14-pc-insns*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-instructions-use-singleton-scalar-keys-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-checked-instruction-uses-singleton-keys-for-its-scalar-templates
  (implies (and (natp pc) (< pc (len instructions))
                (s03-instructions-use-singleton-scalar-keys-p instructions))
    (s03-scalar-templates-are-singleton-keys-p (cdr (nth pc instructions))))
  :hints (("Goal" :induct (nth pc instructions)
           :in-theory (e/d (nth s03-instructions-use-singleton-scalar-keys-p)
                           (s03-scalar-templates-are-singleton-keys-p))))))

(local (defthmd s03-a-selected-scalar-template-resolves-to-its-bank-only
  (let* ((template (nth arg templates))
         (bank (car template)))
    (implies (and (natp arg) (s03-scalar-bank-row bank)
                  (s03-scalar-templates-are-singleton-keys-p templates))
      (equal (acl2::tp-address template indexes) (list bank))))
  :hints (("Goal" :induct (nth arg templates)
           :in-theory (enable nth s03-scalar-templates-are-singleton-keys-p s03-scalar-bank-row
                              acl2::tp-address acl2::tp-indices)))))

(local (defthmd s03-a-named-scalar-destination-requires-a-first-template
  (implies (s03-scalar-bank-row (caar templates))
    (consp templates))
  :hints (("Goal" :in-theory (enable s03-scalar-bank-row assoc-equal)))))

(defthmd s03-a-sampled-pre-head-scalar-destination-has-no-array-index
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (instruction (nth pc *s14-pc-insns*))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (bank (caadr instruction)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (s03-scalar-bank-row bank))
      (equal (acl2::tp-address (cadar decoded) (cadr decoded)) (list bank))))
  :hints (("Goal"
           :use (s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 s03-the-checked-source-table-uses-singleton-scalar-keys
                 (:instance s03-a-checked-instruction-uses-singleton-keys-for-its-scalar-templates
                            (instructions *s14-pc-insns*))
                 (:instance s03-a-named-scalar-destination-requires-a-first-template
                            (templates (cdar (acl2::s03-sampled-decoded-instruction sampled))))
                 (:instance s03-a-selected-scalar-template-resolves-to-its-bank-only
                            (arg 0) (templates (cdar (acl2::s03-sampled-decoded-instruction sampled)))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))))
           :in-theory (union-theories '(nth zp (:e len) (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
           :do-not-induct t)))
