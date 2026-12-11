(in-package "SV")
(include-book "source-sampled-pre-head-projection-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-trained-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-issued-argument-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-fitted-projection-templates-select-two-scratch-words-and-a-trained-coefficient
  (implies (s03-pre-head-projection-site-p pc)
    (let* ((insn (nth pc *s14-pc-insns*)) (operands (cddr insn)))
      (and (equal (car insn) :mac) (natp pc) (< pc 98)
           (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
           (< 2 (len operands))
           (s03-ordinary-reference-bank-row (car (nth 0 operands)))
           (s03-ordinary-reference-bank-row (car (nth 2 operands))))))
  :hints (("Goal" :in-theory (enable s03-pre-head-projection-site-p s03-ordinary-reference-bank-row)
           :do-not-induct t))))

(local (defthmd s03-an-index-in-three-ports-is-one-of-the-three-numbered-ports
  (implies (and (natp arg) (< arg 3))
    (member-equal arg '(0 1 2)))
  :hints (("Goal" :in-theory (enable natp member-equal) :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (entry '(list 1 0 pc 0 i j k ell pos limit))
       (fetch-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetch `(mv-nth 1 (s03-work-edge ,fetch-env)))
       (fetched `(mv-nth 0 (s03-work-edge ,fetch-env)))
       (wait-env `(s03-source-edge-environment ,fetched wait-pin ,common))
       (wait `(mv-nth 1 (s03-work-edge ,wait-env)))
       (waited `(mv-nth 0 (s03-work-edge ,wait-env)))
       (issue-env `(s03-source-edge-environment ,waited issue-pin ,common))
       (issue `(mv-nth 1 (s03-work-edge ,issue-env)))
       (post `(mv-nth 2 (s03-work-edge ,issue-env)))
       (observed `(mv-nth 0 (s03-core-effect-probe-pair ,issue-env ,issue ,post)))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (op `(car ,tx))
       (args `(cadr ,tx))
       (vector `(s260-port-values (s260-operand-outputs) ,observed))
       (words `(take (s260-operation-arity ,op) ,vector))
       (projection-words `(take 3 ,vector))
       (witness `(s03-each-numbered-issued-argument-matches-p-witness ,args ,projection-words :mac ,observed))
       (coefficient `(cadr (nth 1 ,args)))
       (boundary
        `((s03-pre-head-projection-site-p pc)
          (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (equal (s03-pre-head-saved-cursor prior) ,entry) (consp (acl2::tp-get :plan sampled))
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" ,wait) 0)
          (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" ,issue) 0))))
    `(progn
       (local (defthmd s03-the-reached-projection-transaction-is-the-three-operand-sampled-mac
         (implies (and ,@boundary)
           (and (equal ,op :mac) (true-listp ,args) (equal (len ,args) 3)
                (implies (and (natp arg) (< arg (len ,args)))
                  (s03-reference-argument-pair-p (nth arg ,args)))))
         :hints (("Goal"
                  :use (s03-the-fitted-projection-templates-select-two-scratch-words-and-a-trained-coefficient
                        (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                                   (rom ,rom) (age 0))
                        (:instance s03-the-pre-head-issue-argument-shape-matches-the-direct-port-count-and-indexed-response
                                   (rom ,rom) (age 0)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p
                                               acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                               car-cons cdr-cons (:e member-equal) (:e s260-operation-arity)
                                               (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-projection-coefficient-uses-the-observed-middle-port
         (implies (and ,@boundary)
           (equal (s260-pin-word (nth 1 ,vector) 64 t) ,coefficient))
         :hints (("Goal"
                  :use (s03-the-fitted-projection-templates-select-two-scratch-words-and-a-trained-coefficient
                        stories260k-fit03-the-released-trained-weight-read-and-issue-carry-the-exact-reference-coefficient
                        (:instance s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
                                   (env ,issue-env))
                        (:instance bitops::signed-byte-p-incr
                                   (bitops::a 10) (bitops::b 64) (bitops::x ,coefficient))
                        (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                                   (width 64) (word ,coefficient)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p (:e equal) (:e <) (:e posp))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-each-numbered-projection-observed-word-is-the-sampled-reference-argument
         (implies (and ,@boundary (natp arg) (< arg (len ,args)))
           (and (s03-reference-argument-pair-p (nth arg ,args))
                (equal (s03-observed-argument-word-at-index arg ,words ,op ,observed)
                       (cadr (nth arg ,args)))))
         :hints (("Goal"
                  :use (s03-the-reached-projection-transaction-is-the-three-operand-sampled-mac
                        s03-the-fitted-projection-templates-select-two-scratch-words-and-a-trained-coefficient
                        s03-an-index-in-three-ports-is-one-of-the-three-numbered-ports
                        s03-the-projection-coefficient-uses-the-observed-middle-port
                        (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                                   (rom ,rom) (age 0))
                        (:instance s03-the-numbered-scalar-or-scratch-argument-is-the-value-in-the-actual-issue-observer (arg 0))
                        (:instance s03-the-numbered-scalar-or-scratch-argument-is-the-value-in-the-actual-issue-observer (arg 2))
                        (:instance s03-in-range-observer-words-come-directly-from-the-measured-operand-vector
                                   (arity 3) (words ,vector) (op ,op) (pre ,observed)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                               member-equal car-cons cdr-cons (:e equal) (:e <) (:e natp)
                                               (:e nth) (:e s260-operation-arity))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-observed-projection-mac-matches-each-numbered-argument
         (implies (and ,@boundary)
           (s03-each-numbered-issued-argument-matches-p ,args ,projection-words :mac ,observed))
         :hints (("Goal"
                  :use ((:instance s03-the-reached-projection-transaction-is-the-three-operand-sampled-mac
                                   (arg ,witness))
                        (:instance s03-each-numbered-projection-observed-word-is-the-sampled-reference-argument
                                   (arg ,witness)))
                  :expand ((s03-each-numbered-issued-argument-matches-p ,args ,projection-words :mac ,observed))
                  :in-theory (union-theories '((:e s260-operation-arity)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-specialized-projection-issue-observer-reads-all-three-sampled-reference-operands
         (implies (and ,@boundary)
           (s03-issued-word-matches-each-reference-argument-p ,args ,words ,op ,observed))
         :hints (("Goal"
                  :use (s03-the-reached-projection-transaction-is-the-three-operand-sampled-mac
                        s03-the-observed-projection-mac-matches-each-numbered-argument
                        (:instance s03-numbered-observed-word-agreement-covers-the-complete-issued-argument-list
                                   (args ,args) (words ,projection-words) (op :mac) (pre ,observed)))
                  :in-theory (union-theories '((:e s260-operation-arity)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
