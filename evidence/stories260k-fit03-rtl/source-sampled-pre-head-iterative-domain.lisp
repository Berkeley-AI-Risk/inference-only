(in-package "SV")
(include-book "source-pre-head-reference-fresh-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-opcodes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-literal-divisors"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-iterative-domains"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun s03-the-numbered-root-site-check (count)
  (if (zp count) t
    (let ((site (1- count)))
      (and (equal (equal (car (nth site *s14-pc-insns*)) :isqrt)
                  (if (member-equal site '(5 62 93)) t nil))
           (s03-the-numbered-root-site-check site))))))

(local (defthmd s03-all-pre-head-numbered-templates-identify-the-three-root-sites
  (s03-the-numbered-root-site-check 98)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-the-numbered-root-site-check)) (theory 'minimal-theory))))))

(local (defthmd s03-the-bounded-template-check-covers-each-numbered-root-site
  (implies (and (natp pc) (< pc (nfix count)) (s03-the-numbered-root-site-check count)
                (equal (car (nth pc *s14-pc-insns*)) :isqrt))
    (member-equal pc '(5 62 93)))
  :hints (("Goal" :induct (s03-the-numbered-root-site-check count)
           :in-theory (enable s03-the-numbered-root-site-check)))))

(local (defthmd s03-the-sampled-transaction-operator-is-the-numbered-template-operator
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (equal (car tx) (car (nth pc *s14-pc-insns*)))))
  :hints (("Goal"
           :use s03-the-selected-pre-head-template-has-the-numbered-site-arguments
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction car-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-reached-sampled-iterative-transaction-supplies-the-fitted-operand-domain
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (code (car (s14-progress-decode pc pos))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-equal code '(9 11)))
      (if (equal code 11)
          (unsigned-byte-p 45 (cadar (cadr tx)))
        (posp (cadadr (cadr tx))))))
  :hints (("Goal"
           :use (m5d-running-hardware-has-the-source-coordinate
                 s03-the-fit03-pre-head-decoder-encodes-the-reference-template-operation
                 s03-all-pre-head-numbered-templates-identify-the-three-root-sites
                 (:instance s03-the-bounded-template-check-covers-each-numbered-root-site (count 98))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 (:instance s03-the-sampled-transaction-operator-is-the-numbered-template-operator
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-sampled-reference-divisor-is-positive-where-the-fitted-template-uses-a-literal
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-the-active-sampled-pre-head-transaction-is-the-fresh-reference-at-its-fitted-site
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::s03-the-fresh-numerical-prefix-has-an-in-range-radicand-or-positive-memory-divisor
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)
                            (acl2::tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p acl2::m5d-fitted-prefix-transaction
                                        len true-listp nth member-equal car-cons cdr-cons
                                        (:e zp) (:e nfix) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
