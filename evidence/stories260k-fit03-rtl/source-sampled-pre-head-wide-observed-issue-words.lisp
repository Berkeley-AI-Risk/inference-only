(in-package "SV")
(include-book "source-sampled-pre-head-wide-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-issued-argument-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-wide-product-operator-has-only-direct-ports
  (implies (member-equal op '(:mul :mac :msub))
    (and (natp (s260-operation-arity op))
         (< (s260-operation-arity op) 4)
         (not (member-equal op '(:embed :lut)))))
  :hints (("Goal" :in-theory (enable member-equal s260-operation-arity)
           :do-not-induct t))))

(local (defthmd s03-a-wide-argument-index-selects-a-defined-width
  (implies (and (member-equal op '(:mul :mac :msub))
                (natp arg) (< arg (s260-operation-arity op)))
    (let ((width (s03-wide-product-argument-width op arg)))
      (and (posp width) (<= width 64))))
  :hints (("Goal" :cases ((equal arg 0) (equal arg 1) (equal arg 2))
           :in-theory (enable member-equal s260-operation-arity s03-wide-product-argument-width)
           :do-not-induct t))))

(local (defthmd s03-a-checked-wide-word-decodes-to-the-signed-reference-value
  (b* ((arity (s260-operation-arity op)) (value (cadr (nth arg args))))
    (implies (and (member-equal op '(:mul :mac :msub)) (natp arg) (< arg arity)
                  (s03-wide-numbered-issue-matches-p arg op args measured))
      (equal (s03-observed-argument-word-at-index arg (take arity measured) op pre)
             value)))
  :hints (("Goal"
           :use (s03-a-wide-product-operator-has-only-direct-ports
                 s03-a-wide-argument-index-selects-a-defined-width
                 (:instance bitops::signed-byte-p-incr
                            (bitops::x (cadr (nth arg args)))
                            (bitops::a (s03-wide-product-argument-width op arg)) (bitops::b 64))
                 (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (width 64) (word (cadr (nth arg args))))
                 (:instance s03-in-range-observer-words-come-directly-from-the-measured-operand-vector
                            (arity (s260-operation-arity op)) (words measured)))
           :in-theory (union-theories '(s03-wide-numbered-issue-matches-p posp natp (:e equal) (:e posp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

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
       (arity `(s260-operation-arity ,op))
       (vector `(s260-port-values (s260-operand-outputs) ,observed))
       (words `(take ,arity ,vector))
       (witness `(s03-each-numbered-issued-argument-matches-p-witness ,args ,words ,op ,observed))
       (boundary
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s14-progress-domain ,entry) (equal (s03-pre-head-saved-cursor prior) ,entry)
          (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
          (not (s03-pre-head-projection-site-p pc))
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (member-equal ,op '(:mul :mac :msub))
          (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" ,wait) 0)
          (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" ,issue) 0))))
    `(progn
       (local (defthmd s03-a-wide-reference-argument-is-a-pair-within-the-direct-operand-vector
         (implies (and ,@boundary)
           (and (true-listp ,args)
                (implies (and (natp arg) (< arg (len ,args)))
                  (and (s03-reference-argument-pair-p (nth arg ,args))
                       (< arg ,arity)))))
         :hints (("Goal"
                  :use ((:instance s03-a-wide-product-operator-has-only-direct-ports (op ,op))
                        (:instance s03-the-pre-head-issue-argument-shape-matches-the-direct-port-count-and-indexed-response
                                   (age 0) (rom ,rom)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p acl2::unicity-of-0
                                               acl2::fix natp (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-numbered-wide-observed-operand-is-the-sampled-reference-word
         (implies (and ,@boundary (natp arg) (< arg (len ,args)))
           (and (s03-reference-argument-pair-p (nth arg ,args))
                (equal (cadr (nth arg ,args))
                       (s03-observed-argument-word-at-index arg ,words ,op ,observed))))
         :hints (("Goal"
                  :use (s03-a-wide-reference-argument-is-a-pair-within-the-direct-operand-vector
                        stories260k-fit03-every-numbered-sampled-wide-product-operand-fits-and-matches-its-physical-issue
                        (:instance s03-a-checked-wide-word-decodes-to-the-signed-reference-value
                                   (op ,op) (args ,args) (measured ,vector) (pre ,observed))
                        (:instance s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
                                   (env ,issue-env)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-wide-product-issue-observer-reads-every-sampled-reference-operand
         (implies (and ,@boundary)
           (s03-issued-word-matches-each-reference-argument-p ,args ,words ,op ,observed))
         :hints (("Goal"
                  :use ((:instance s03-a-wide-reference-argument-is-a-pair-within-the-direct-operand-vector
                                   (arg ,witness))
                        (:instance s03-a-numbered-wide-observed-operand-is-the-sampled-reference-word (arg ,witness))
                        (:instance s03-numbered-observed-word-agreement-covers-the-complete-issued-argument-list
                                   (args ,args) (words ,words) (op ,op) (pre ,observed)))
                  :expand ((s03-each-numbered-issued-argument-matches-p ,args ,words ,op ,observed))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
