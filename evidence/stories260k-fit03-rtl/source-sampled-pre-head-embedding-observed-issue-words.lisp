(in-package "SV")
(include-book "source-sampled-pre-head-observed-embedding-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-embedding-lane"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-issued-argument-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-third-observed-embedding-argument-is-its-signed-rom-response
  (equal (s03-observed-argument-word-at-index 2 (take 2 words) :embed pre)
         (s260-pin-word (s260-core-pin "weight_q" pre) 10 t))
  :hints (("Goal" :in-theory (union-theories '(s03-observed-argument-word-at-index acl2::len-of-take
                                               (:e nfix) (:e <) (:e equal) (:e natp))
                                             (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-last-of-three-reference-arguments-is-the-third
  (implies (and (true-listp args) (equal (len args) 3))
    (equal (cadar (last args)) (cadr (nth 2 args))))
  :hints (("Goal"
           :expand ((len args) (len (cdr args)) (len (cddr args)) (len (cdddr args)))
           :in-theory (enable last len nth)
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (entry '(list 1 0 1 0 lane 0 0 0 pos limit))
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
       (ref-fetch `(mv-nth 0 (acl2::ts-core-clock ,rom sampled)))
       (ref-wait `(mv-nth 0 (acl2::ts-core-clock ,rom ,ref-fetch)))
       (greedy-fetch `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (greedy-wait `(mv-nth 0 (acl2::tp-engine ,rom ,greedy-fetch)))
       (cache-fetch `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (cache-wait `(acl2::m5d-cache-shadow-step ,rom ,greedy-fetch (car ,cache-fetch) (cadr ,cache-fetch)))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (op `(car ,tx))
       (args `(cadr ,tx))
       (vector `(s260-port-values (s260-operand-outputs) ,observed))
       (words `(take (s260-operation-arity ,op) ,vector))
       (embedding-words `(take 2 ,vector))
       (witness `(s03-each-numbered-issued-argument-matches-p-witness ,args ,embedding-words :embed ,observed))
       (boundary
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s14-progress-domain ,entry) (equal (s03-pre-head-saved-cursor prior) ,entry)
          (consp (acl2::tp-get :plan sampled)) (natp pos)
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" ,wait) 0)
          (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" ,issue) 0))))
    `(progn
       (local (defthmd s03-the-reached-embedding-reference-transaction-has-two-direct-arguments-and-one-indexed-argument
         (implies (and ,@boundary)
           (and (equal ,op :embed) (true-listp ,args) (equal (len ,args) 3)
                (implies (and (natp arg) (< arg (len ,args)))
                  (s03-reference-argument-pair-p (nth arg ,args)))))
         :hints (("Goal"
                  :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                                   (rom ,rom) (pc 1) (age 0) (i lane) (j 0) (k 0) (ell 0))
                        (:instance s03-the-pre-head-issue-argument-shape-matches-the-direct-port-count-and-indexed-response
                                   (rom ,rom) (pc 1) (age 0) (i lane) (j 0) (k 0) (ell 0)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p
                                               acl2::s03-sampled-decoded-transaction acl2::tp-transaction car-cons cdr-cons
                                               (:e nth) (:e member-equal) (:e s260-operation-arity)
                                               (:e equal) (:e <) (:e natp) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-two-intake-clocks-deliver-the-original-sampled-embedding-lane-to-issue
         (implies (and ,@boundary)
           (equal (s260-pin-word (nth 1 ,vector) 64 t) (cadr (nth 1 ,args))))
         :hints (("Goal"
                  :use ((:instance s03-the-two-released-intake-clocks-leave-the-original-transaction-ready-to-issue
                                   (rom ,rom) (pc 1) (i lane) (j 0) (k 0) (ell 0))
                        (:instance s03-the-observed-embedding-lane-is-the-second-sampled-reference-issue-operand
                                   (rom ,rom) (prior ,waited) (pin issue-pin)
                                   (sampled ,ref-wait) (greedy ,greedy-wait)
                                   (shadow (car ,cache-wait)) (dirty (cadr ,cache-wait))))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                               nth car-cons cdr-cons (:e equal) (:e <) (:e natp) (:e zp) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-first-observed-embedding-word-is-the-sampled-token
         (implies (and ,@boundary)
           (equal (s260-pin-word (nth 0 ,vector) 64 t) (cadr (nth 0 ,args))))
         :hints (("Goal"
                  :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                                   (rom ,rom) (pc 1) (age 0) (i lane) (j 0) (k 0) (ell 0))
                        (:instance s03-the-numbered-scalar-or-scratch-argument-is-the-value-in-the-actual-issue-observer
                                   (pc 1) (arg 0) (i lane) (j 0) (k 0) (ell 0)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons
                                               (:e nth) (:e s03-scalar-bank-row) (:e equal)
                                               (:e <) (:e len) (:e natp))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-each-observed-embedding-word-is-the-sampled-token-lane-or-coefficient
         (implies (and ,@boundary (natp arg) (< arg (len ,args)))
           (and (s03-reference-argument-pair-p (nth arg ,args))
                (equal (s03-observed-argument-word-at-index arg ,words ,op ,observed)
                       (cadr (nth arg ,args)))))
         :hints (("Goal"
                  :cases ((equal arg 0) (equal arg 1) (equal arg 2))
                  :use (s03-the-reached-embedding-reference-transaction-has-two-direct-arguments-and-one-indexed-argument
                        s03-the-two-intake-clocks-deliver-the-original-sampled-embedding-lane-to-issue
                        s03-the-observed-embedding-coefficient-is-the-final-sampled-reference-issue-word
                        s03-the-first-observed-embedding-word-is-the-sampled-token
                        (:instance s03-the-last-of-three-reference-arguments-is-the-third (args ,args))
                        (:instance s03-the-third-observed-embedding-argument-is-its-signed-rom-response
                                   (words ,vector) (pre ,observed))
                        (:instance s03-in-range-observer-words-come-directly-from-the-measured-operand-vector
                                   (arity 2) (words ,vector) (op ,op) (pre ,observed)))
                  :in-theory (union-theories '(natp (:e equal) (:e <) (:e s260-operation-arity))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-observed-embedding-instruction-matches-each-numbered-argument
         (implies (and ,@boundary)
           (s03-each-numbered-issued-argument-matches-p ,args ,embedding-words :embed ,observed))
         :hints (("Goal"
                  :use ((:instance s03-the-reached-embedding-reference-transaction-has-two-direct-arguments-and-one-indexed-argument
                                   (arg ,witness))
                        (:instance s03-each-observed-embedding-word-is-the-sampled-token-lane-or-coefficient (arg ,witness)))
                  :expand ((s03-each-numbered-issued-argument-matches-p ,args ,embedding-words :embed ,observed))
                  :in-theory (union-theories '((:e s260-operation-arity)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-embedding-issue-observer-reads-the-exact-token-lane-and-coefficient
         (implies (and ,@boundary)
           (s03-issued-word-matches-each-reference-argument-p ,args ,words ,op ,observed))
         :hints (("Goal"
                  :use (s03-the-reached-embedding-reference-transaction-has-two-direct-arguments-and-one-indexed-argument
                        s03-the-observed-embedding-instruction-matches-each-numbered-argument
                        (:instance s03-numbered-observed-word-agreement-covers-the-complete-issued-argument-list
                                   (args ,args) (words ,embedding-words) (op :embed) (pre ,observed)))
                  :in-theory (union-theories '((:e s260-operation-arity)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
