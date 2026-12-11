(in-package "SV")
(include-book "source-sampled-pre-head-opening-issue-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-issued-argument-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-only-opening-argument-matches-the-single-observed-word
  (implies (and (true-listp args) (equal (len args) 1)
                (s03-reference-argument-pair-p (car args))
                (equal (cadar args) (s260-pin-word (car words) 64 t)))
    (s03-issued-word-matches-each-reference-argument-p args (take 1 words) :copy pre))
  :hints (("Goal" :cases ((consp args) (consp (cdr args)))
           :expand ((len args) (len (cdr args)) (true-listp args) (true-listp (cdr args))
                    (s03-issued-word-matches-each-reference-argument-p args (list (car words)) :copy pre))
           :in-theory (e/d (s03-reference-argument-pair-p s03-issued-word-matches-each-reference-argument-p
                            endp len true-listp acl2::take-of-1)
                           (s260-pin-word))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (entry '(list 1 0 0 0 0 0 0 0 pos limit))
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
       (boundary
        `((equal (s03-pre-head-saved-cursor prior) ,entry)
          (s03-sampled-source-cursor-aligned-p prior ,rom sampled greedy tail shadow dirty)
          (consp (acl2::tp-get :plan sampled))
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape sampled) prior)
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (equal (car (s03-service-sampler-state prior)) 0)
          (equal (car fetch-pin) 1) (bitp (cadr fetch-pin)) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (bitp (cadr wait-pin)) (equal (s03-head-contact "cancel" ,wait) 0))))
    `(progn
       (local (defthmd s03-the-opening-transaction-is-a-copy-with-one-reference-pair
         (implies (and ,@boundary)
           (and (equal ,op :copy) (true-listp ,args) (equal (len ,args) 1)
                (s03-reference-argument-pair-p (car ,args))))
         :hints (("Goal"
                  :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                                   (rom ,rom) (pc 0) (age 0) (i 0) (j 0) (k 0) (ell 0))
                        (:instance s03-the-pre-head-issue-argument-shape-matches-the-direct-port-count-and-indexed-response
                                   (rom ,rom) (pc 0) (age 0) (i 0) (j 0) (k 0) (ell 0) (arg 0)))
                  :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction nth
                                               car-cons cdr-cons (:e nth) (:e member-equal) (:e s260-operation-arity)
                                               (:e equal) (:e natp) (:e <) (:e zp) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-opening-copy-issue-observer-reads-its-complete-sampled-reference-argument-list
         (implies (and ,@boundary)
           (s03-issued-word-matches-each-reference-argument-p ,args ,words ,op ,observed))
         :hints (("Goal"
                  :use (s03-the-opening-transaction-is-a-copy-with-one-reference-pair
                        stories260k-fit03-the-opening-issue-observer-reads-the-original-sampled-reference-argument
                        (:instance s03-the-only-opening-argument-matches-the-single-observed-word
                                   (args ,args) (words ,vector) (pre ,observed)))
                  :in-theory (union-theories '((:e s260-operation-arity)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
