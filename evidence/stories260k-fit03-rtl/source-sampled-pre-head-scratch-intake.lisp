(in-package "SV")
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-equal-coordinates-have-the-same-ordinary-scratch-intake-keys
  (implies (acl2::s03-normalized-reference-index-environments-agree-p left right)
    (equal (s03-ordinary-reference-read-keys bank templates left)
           (s03-ordinary-reference-read-keys bank templates right)))
  :hints (("Goal"
           :induct (len templates)
           :in-theory (union-theories '(s03-ordinary-reference-read-keys len (:induction len)
                                        endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :use ((:instance acl2::s03-equal-reference-coordinates-resolve-the-same-reference-address
                            (acl2::left left) (acl2::right right) (acl2::address (car templates))))))))

(defthm stories260k-fit03-released-intake-reads-every-ordinary-operand-requested-by-the-decoded-sampled-instruction
  (b* (((mv & pre post) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (ram (acl2::tp-get :ram sampled))
       (row (s03-ordinary-reference-bank-row bank)))
    (implies (and row (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (member-equal key (s03-ordinary-reference-read-keys bank (cddar decoded) (cadr decoded)))
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (s03-marked-ordinary-banks-agree-p prior ram marks))
      (equal (svex-env-lookup (s260-array-q-key (car row)) post)
             (loghead (cadr row) (acl2::tp-read key ram nil nil)))))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments (age 0))
                 (:instance s03-equal-coordinates-have-the-same-ordinary-scratch-intake-keys
                            (templates (cddr (nth pc *s14-pc-insns*)))
                            (left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (right (acl2::s03-numbered-site-index-environment i j k ell pos)))
                 (:instance acl2::s03-equal-reference-coordinates-have-the-same-defined-operand-requirements
                            (acl2::operands (cddr (nth pc *s14-pc-insns*)))
                            (acl2::left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (acl2::right (acl2::s03-numbered-site-index-environment i j k ell pos))
                            (acl2::marks marks))
                 (:instance acl2::stories260k-fit03-a-ready-common-reference-engine-has-a-defined-scratch-read-for-each-decoded-operand
                            (acl2::engine-state sampled) (acl2::marks marks))
                 (:instance stories260k-fit03-a-released-ready-intake-carries-the-reference-bits-for-every-requested-ordinary-operand
                            (ram (acl2::tp-get :ram sampled))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p
                                        acl2::s03-sampled-decoded-instruction
                                        acl2::s03-numbered-site-index-environment)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
