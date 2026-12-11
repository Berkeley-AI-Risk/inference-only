(in-package "SV")
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-addresses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun s03-site-ordinary-templates-are-indexed-p (operands)
  (if (endp operands) t
    (and (implies (s03-ordinary-reference-bank-row (caar operands))
                  (consp (cdar operands)))
         (s03-site-ordinary-templates-are-indexed-p (cdr operands))))))

(local (defun s03-pre-head-site-ordinary-templates-are-indexed-p (sites)
  (if (endp sites) t
    (and (s03-site-ordinary-templates-are-indexed-p (cddar sites))
         (s03-pre-head-site-ordinary-templates-are-indexed-p (cdr sites))))))

(local (defthmd s03-all-pre-head-site-ordinary-templates-are-indexed
  (s03-pre-head-site-ordinary-templates-are-indexed-p *s14-pc-insns*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-head-site-ordinary-templates-are-indexed-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-ordinary-templates-at-a-smaller-site-are-indexed
  (implies (and (natp pc) (< pc (len sites))
                (s03-pre-head-site-ordinary-templates-are-indexed-p sites))
    (s03-site-ordinary-templates-are-indexed-p (cddr (nth pc sites))))
  :hints (("Goal" :induct (nth pc sites)
           :in-theory (e/d (nth s03-pre-head-site-ordinary-templates-are-indexed-p)
                           (s03-site-ordinary-templates-are-indexed-p))))))

(local (defthmd s03-the-numbered-ordinary-template-is-indexed
  (let ((template (nth arg operands)))
    (implies (and (natp arg) (< arg (len operands))
                  (s03-site-ordinary-templates-are-indexed-p operands)
                  (s03-ordinary-reference-bank-row (car template)))
      (consp (cdr template))))
  :hints (("Goal" :induct (nth arg operands)
           :in-theory (e/d (nth s03-site-ordinary-templates-are-indexed-p)
                           (s03-ordinary-reference-bank-row))))))

(local (defthmd s03-an-indexed-ordinary-template-has-a-key-in-its-argument-list
  (b* ((template (nth arg operands))
       (bank (car template))
       (key (acl2::tp-address template indexes)))
    (implies (and (natp arg) (< arg (len operands)) (consp (cdr template))
                  (s03-ordinary-reference-bank-row bank))
      (and (equal (car key) bank) (consp (cdr key))
           (assoc-equal key (acl2::tp-args operands indexes ram rom tape)))))
  :hints (("Goal"
           :induct (nth arg operands)
           :in-theory (e/d (nth acl2::tp-args acl2::tp-address acl2::tp-indices
                            s03-ordinary-reference-bank-row assoc-equal member-equal)
                           (acl2::tp-index acl2::tp-read))))))

(local (defthm s03-an-argument-key-survives-the-reference-extra-rom-argument
  (implies (assoc-equal key args)
    (assoc-equal key (append args extra)))
  :hints (("Goal" :induct (append args extra)))))

(local (defthmd s03-a-declared-scratch-argument-is-in-the-decoded-transaction
  (let* ((operands (cddar decoded))
         (key (acl2::tp-address (nth arg operands) (cadr decoded))))
    (implies (assoc-equal key (acl2::tp-args operands (cadr decoded) ram rom tape))
      (assoc-equal key (cadr (acl2::tp-transaction decoded ram rom tape)))))
  :hints (("Goal"
           :in-theory (e/d (acl2::tp-transaction)
                           (acl2::tp-args acl2::tp-address acl2::tp-index acl2::tp-read
                            acl2::tp-value assoc-equal binary-append))
           :do-not-induct t))))

(defthmd s03-a-numbered-ordinary-scratch-operand-has-an-indexed-key-in-the-active-sampled-transaction
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (template (nth arg operands))
       (bank (car template))
       (key (acl2::tp-address template (cadr decoded))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg (len operands)) (s03-ordinary-reference-bank-row bank))
      (and (equal (car key) bank) (consp (cdr key))
           (assoc-equal key (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
  :hints (("Goal"
           :use (s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 s03-all-pre-head-site-ordinary-templates-are-indexed
                 (:instance s03-the-ordinary-templates-at-a-smaller-site-are-indexed
                            (sites *s14-pc-insns*))
                 (:instance s03-the-numbered-ordinary-template-is-indexed
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled))))
                 (:instance s03-an-indexed-ordinary-template-has-a-key-in-its-argument-list
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-a-declared-scratch-argument-is-in-the-decoded-transaction
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction (:e len) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
