(in-package "SV")
(include-book "source-sampled-pre-head-iterative-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-issued-argument-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-iterative-issue-uses-exactly-its-direct-operand-ports
  (implies (posp (s03-iterative-issue-argument-count op))
    (and (equal (s260-operation-arity op) (s03-iterative-issue-argument-count op))
         (natp (s260-operation-arity op)) (< (s260-operation-arity op) 4)
         (not (member-equal op '(:embed :lut)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-iterative-issue-argument-count s260-operation-arity
                                        member-equal (:e equal) (:e posp) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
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
       (width `(s260-operation-arity ,op))
       (words `(take ,width ,vector))
       (witness `(s03-each-numbered-issued-argument-matches-p-witness ,args ,words ,op ,observed))
       (value `(cadr (nth arg ,args)))
       (entry '(list 1 0 pc 0 i j k ell pos limit))
       (boundary `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
                     (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                     (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                     (equal (s03-pre-head-saved-cursor prior) ,entry)
                     (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                     (posp (s03-iterative-issue-argument-count ,op))
                     (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" ,fetch) 0)
                     (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" ,wait) 0)
                     (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" ,issue) 0))))
    `(progn
       (local (defthmd s03-an-iterative-reference-argument-has-the-shape-and-index-of-a-direct-port
         (implies (and ,@boundary)
           (and (true-listp ,args)
                (implies (and (natp arg) (< arg (len ,args)))
                  (and (s03-reference-argument-pair-p (nth arg ,args))
                       (< arg ,width) (< arg (s03-iterative-issue-argument-count ,op)) (< arg 4)))))
         :hints (("Goal"
                  :use ((:instance s03-an-iterative-issue-uses-exactly-its-direct-operand-ports (op ,op))
                        (:instance s03-the-pre-head-issue-argument-shape-matches-the-direct-port-count-and-indexed-response
                                   (rom ,rom) (age 0)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p acl2::unicity-of-0
                                               acl2::fix natp (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-numbered-iterative-observed-operand-is-the-sampled-reference-word
         (implies (and ,@boundary (natp arg) (< arg (len ,args)))
           (and (s03-reference-argument-pair-p (nth arg ,args))
                (equal ,value (s03-observed-argument-word-at-index arg ,words ,op ,observed))))
         :hints (("Goal"
                  :use (s03-an-iterative-reference-argument-has-the-shape-and-index-of-a-direct-port
                        (:instance s03-an-iterative-issue-uses-exactly-its-direct-operand-ports (op ,op))
                        s03-a-required-iterative-issue-word-encodes-the-exact-sampled-reference-operand
                        (:instance s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
                                   (env ,issue-env))
                        (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                                   (width 64) (word ,value))
                        (:instance s03-in-range-observer-words-come-directly-from-the-measured-operand-vector
                                   (arity ,width) (words ,vector) (op ,op) (pre ,observed)))
                  :in-theory (union-theories '(s03-signed-issue-word-agrees-p posp natp (:e posp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-iterative-pre-head-issue-observer-reads-every-sampled-reference-operand
         (implies (and ,@boundary)
           (s03-issued-word-matches-each-reference-argument-p ,args ,words ,op ,observed))
         :hints (("Goal"
                  :use ((:instance s03-an-iterative-reference-argument-has-the-shape-and-index-of-a-direct-port
                                   (arg ,witness))
                        (:instance s03-a-numbered-iterative-observed-operand-is-the-sampled-reference-word
                                   (arg ,witness))
                        (:instance s03-numbered-observed-word-agreement-covers-the-complete-issued-argument-list
                                   (args ,args) (words ,words) (op ,op) (pre ,observed)))
                  :expand ((s03-each-numbered-issued-argument-matches-p ,args ,words ,op ,observed))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
