(in-package "SV")
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-rotary-site-operand (pc)
  (cdr (assoc-equal pc '((22 1 :cos) (23 2 :sin) (24 1 :sin) (25 2 :cos)
                         (30 1 :cos) (31 2 :sin) (32 1 :sin) (33 2 :cos)))))

(defund s03-rotary-reference-key (pc i pos)
  (list :rom (cadr (s03-rotary-site-operand pc)) 0 (nfix pos) (mod (nfix i) 4)))

(local (defthmd s03-a-rotary-site-declares-its-cosine-or-sine-argument-at-the-checked-position
  (let* ((site (s03-rotary-site-operand pc))
         (operands (cddr (nth pc *s14-pc-insns*)))
         (arg (car site)))
    (implies site
      (and (natp pc) (< pc 98) (natp arg) (< arg (len operands))
           (equal (nth arg operands) (list :rom (cadr site) 0 'acl2::pos '(acl2::pair acl2::i))))))
  :hints (("Goal"
           :in-theory (enable s03-rotary-site-operand)
           :do-not-induct t))))

(local (defthmd s03-the-numbered-rotary-address-is-the-reference-tensor-coordinate
  (implies (s03-rotary-site-operand pc)
    (equal (acl2::tp-address (list :rom (cadr (s03-rotary-site-operand pc)) 0 'acl2::pos '(acl2::pair acl2::i))
                             (acl2::s03-numbered-site-index-environment i j k ell pos))
           (s03-rotary-reference-key pc i pos)))
  :hints (("Goal"
           :in-theory (e/d (s03-rotary-reference-key acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get
                            acl2::s03-numbered-site-index-environment)
                           (s03-rotary-site-operand mod))
           :do-not-induct t))))

(defthmd s03-a-reached-pre-head-rotary-operand-is-the-sampled-read-of-its-exact-rom-key
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (site (s03-rotary-site-operand pc))
       (key (s03-rotary-reference-key pc i pos))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and site
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)))
      (equal (nth (car site) (cadr tx))
             (list key (acl2::tp-read key (acl2::tp-get :ram sampled) rom (acl2::tp-get :tape sampled))))))
  :hints (("Goal"
           :use (s03-a-rotary-site-declares-its-cosine-or-sine-argument-at-the-checked-position
                 s03-the-numbered-rotary-address-is-the-reference-tensor-coordinate
                 s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 (:instance acl2::s03-equal-reference-coordinates-resolve-the-same-reference-address
                            (acl2::left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (acl2::right (acl2::s03-numbered-site-index-environment i j k ell pos))
                            (acl2::address (nth (car (s03-rotary-site-operand pc))
                                                (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                 (:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::arg (car (s03-rotary-site-operand pc)))
                            (acl2::rom rom) (acl2::sampled sampled)))
           :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
