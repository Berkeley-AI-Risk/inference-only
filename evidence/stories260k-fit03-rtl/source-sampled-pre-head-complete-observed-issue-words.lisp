(in-package "SV")
(include-book "source-sampled-pre-head-issue-class-coverage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-opening-observed-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-embedding-observed-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-observed-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-simple-observed-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-wide-observed-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-projection-observed-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-observed-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-covered-product-or-iterative-operation-uses-one-of-the-two-operand-checks
  (implies (and (member-equal op '(:mul :mac :msub :isqrt :div))
                (not (member-equal op '(:mul :mac :msub))))
    (posp (s03-iterative-issue-argument-count op)))
  :hints (("Goal" :in-theory (enable member-equal s03-iterative-issue-argument-count)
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
       (words `(take (s260-operation-arity ,op) (s260-port-values (s260-operand-outputs) ,observed)))
       (boundary
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s14-progress-domain ,entry) (equal (s03-pre-head-saved-cursor prior) ,entry)
          (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (equal (car fetch-pin) 1) (bitp (cadr fetch-pin)) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (bitp (cadr wait-pin)) (equal (s03-head-contact "cancel" ,wait) 0)
          (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" ,issue) 0)))
       (opening-memory
        `(implies (equal pc 0)
            (and (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
                 (equal (car (s03-service-sampler-state prior)) 0)
                 (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape sampled) prior))))
       (exponential-memory
        `(implies (member-equal pc '(48 76)) (s03-exponential-response-safe-p ,fetch)))
       (agreement `(s03-issued-word-matches-each-reference-argument-p ,args ,words ,op ,observed)))
    `(progn
       (local (defthmd s03-the-opening-pair-issues-its-complete-sampled-reference-argument-list
         (implies (and ,@boundary ,opening-memory (or (equal pc 0) (equal pc 1)))
           ,agreement)
         :hints (("Goal"
                  :use (s03-the-opening-pair-has-only-its-tape-position-and-optional-embedding-lane
                        stories260k-fit03-the-opening-copy-issue-observer-reads-its-complete-sampled-reference-argument-list
                        (:instance stories260k-fit03-the-embedding-issue-observer-reads-the-exact-token-lane-and-coefficient
                                   (lane i)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p (:e unsigned-byte-p) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-ordinary-or-specialized-product-issue-uses-every-reference-word
         (implies (and ,@boundary (< 1 pc) (not (member-equal pc '(48 76))))
           ,agreement)
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-every-reached-pre-head-sampled-transaction-has-a-checked-issue-class
                                   (age 0))
                        (:instance s03-a-covered-product-or-iterative-operation-uses-one-of-the-two-operand-checks
                                   (op ,op))
                        stories260k-fit03-the-simple-pre-head-issue-observer-reads-every-sampled-reference-operand
                        stories260k-fit03-the-wide-product-issue-observer-reads-every-sampled-reference-operand
                        stories260k-fit03-the-specialized-projection-issue-observer-reads-all-three-sampled-reference-operands
                        stories260k-fit03-the-iterative-pre-head-issue-observer-reads-every-sampled-reference-operand)
                  :in-theory (union-theories '(s03-pre-head-issue-operation-covered-p natp (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-pre-head-issue-observer-reads-the-complete-sampled-reference-argument-list
         (implies (and ,@boundary ,opening-memory ,exponential-memory)
           ,agreement)
         :hints (("Goal"
                  :use (s03-the-opening-pair-issues-its-complete-sampled-reference-argument-list
                        s03-the-ordinary-or-specialized-product-issue-uses-every-reference-word
                        (:instance stories260k-fit03-the-exponential-issue-observer-reads-the-exact-accumulator-and-indexed-response
                                   (request-pin wait-pin)))
                  :in-theory (union-theories '(natp (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
