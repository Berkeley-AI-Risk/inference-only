(in-package "SV")
(include-book "source-pre-head-product-reference-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-ordinary-reference-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-pre-head-projection-site-p (pc)
  (if (member-equal pc '(11 15 19 54 68 72 85)) t nil))

(local (defund s03-numbered-projection-controls-agree-p (pc pos)
  (let ((decode (s14-progress-decode pc pos)))
    (and (equal (nth 6 decode) (if (s03-pre-head-projection-site-p pc) 1 0))
         (implies (s03-pre-head-projection-site-p pc) (equal (car decode) 6))))))

(local (defun s03-all-projection-decodes-at-position-agree-p (count pos)
  (if (zp count) t
    (and (s03-numbered-projection-controls-agree-p (1- count) pos)
         (s03-all-projection-decodes-at-position-agree-p (1- count) pos)))))

(local (defun s03-all-projection-decodes-agree-p (count)
  (if (zp count) t
    (and (s03-all-projection-decodes-at-position-agree-p 98 (1- count))
         (s03-all-projection-decodes-agree-p (1- count))))))

(local (defthmd s03-the-checked-projection-decode-grid-covers-each-position
  (implies (and (natp pos) (natp count) (< pos count) (s03-all-projection-decodes-agree-p count))
    (s03-all-projection-decodes-at-position-agree-p 98 pos))
  :hints (("Goal" :induct (s03-all-projection-decodes-agree-p count)
           :in-theory (e/d (s03-all-projection-decodes-agree-p) (s03-all-projection-decodes-at-position-agree-p))))))

(local (defthmd s03-the-checked-projection-decode-row-covers-each-instruction
  (implies (and (natp pc) (natp count) (< pc count) (s03-all-projection-decodes-at-position-agree-p count pos))
    (s03-numbered-projection-controls-agree-p pc pos))
  :hints (("Goal" :induct (s03-all-projection-decodes-at-position-agree-p count pos)
           :in-theory (e/d (s03-all-projection-decodes-at-position-agree-p) (s03-numbered-projection-controls-agree-p))))))

(local (defthmd s03-the-exact-compiled-projection-decode-grid-passes
  (s03-all-projection-decodes-agree-p 128)
  :hints (("Goal" :in-theory (union-theories '((:e s03-all-projection-decodes-agree-p))
                                            (theory 'minimal-theory))))))

(defthmd s03-the-pre-head-controller-enables-the-narrow-engine-exactly-at-the-seven-projection-sites
  (let ((decode (s14-progress-decode pc pos)))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 pos))
      (and (equal (nth 6 decode) (if (s03-pre-head-projection-site-p pc) 1 0))
           (implies (s03-pre-head-projection-site-p pc) (equal (car decode) 6)))))
  :hints (("Goal"
           :use (s03-the-exact-compiled-projection-decode-grid-passes
                 (:instance s03-the-checked-projection-decode-grid-covers-each-position (count 128))
                 (:instance s03-the-checked-projection-decode-row-covers-each-instruction (count 98)))
           :in-theory (union-theories '(s03-numbered-projection-controls-agree-p unsigned-byte-p
                                        integer-range-p natp (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-normalized-projection-sites-read-their-third-operand-from-the-sixteen-bit-n-bank
  (let ((operands (cddr (nth pc *s14-pc-insns*))))
    (implies (and (s03-pre-head-projection-site-p pc) (not (member-equal pc '(54 85))))
      (and (< 2 (len operands)) (equal (car (nth 2 operands)) :n)
           (s03-ordinary-reference-bank-row :n)
           (equal (cadr (s03-ordinary-reference-bank-row :n)) 16))))
  :hints (("Goal" :in-theory (enable s03-pre-head-projection-site-p
                                     s03-ordinary-reference-bank-row)
           :do-not-induct t))))

(local (defthmd s03-the-fit03-attention-and-gate-projections-use-the-checked-sixteen-bit-exception
  (implies (member-equal pc '(54 85))
    (let ((entry (s03-product-exceptional-operand pc 2 i j)))
      (and entry (equal (car entry) 16))))
  :hints (("Goal" :in-theory (enable s03-product-exceptional-operand)))))

(defthmd s03-the-sampled-reference-activation-fits-the-fitted-sixteen-bit-projection-lane
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-pre-head-projection-site-p pc)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)))
      (signed-byte-p 16 (cadr (nth 2 args)))))
  :hints (("Goal"
           :use (s03-the-normalized-projection-sites-read-their-third-operand-from-the-sixteen-bit-n-bank
                 s03-the-fit03-attention-and-gate-projections-use-the-checked-sixteen-bit-exception
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-the-active-sampled-transaction-satisfies-the-narrower-product-lane-widths
                            (arg 2))
                 (:instance stories260k-fit03-each-numbered-ordinary-sampled-scratch-operand-fits-its-signed-source-lane
                            (rom (acl2::stories260k-fixed-rom)) (arg 2))
                 (:instance s03-the-numbered-ordinary-sampled-argument-is-its-signed-scratch-word
                            (rom (acl2::stories260k-fixed-rom)) (arg 2)))
           :in-theory (union-theories '(s03-pre-head-projection-site-p member-equal car-cons cdr-cons
                                        (:e natp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
