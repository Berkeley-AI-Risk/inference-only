(in-package "SV")
(include-book "source-sampled-pre-head-observed-indexed-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-issued-argument-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-second-observed-exponential-argument-is-its-lookup-response
  (equal (s03-observed-argument-word-at-index 1 (take 1 words) :lut pre)
         (s260-pin-word (s260-core-pin "exp_value" pre) 31 nil))
  :hints (("Goal" :in-theory (union-theories '(s03-observed-argument-word-at-index acl2::len-of-take
                                               (:e nfix) (:e <) (:e equal) (:e natp))
                                             (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (entry '(list 1 0 pc 0 i j k ell pos limit))
       (fetch-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetch `(mv-nth 1 (s03-work-edge ,fetch-env)))
       (fetched `(mv-nth 0 (s03-work-edge ,fetch-env)))
       (request-env `(s03-source-edge-environment ,fetched request-pin ,common))
       (request `(mv-nth 1 (s03-work-edge ,request-env)))
       (requested `(mv-nth 0 (s03-work-edge ,request-env)))
       (issue-env `(s03-source-edge-environment ,requested issue-pin ,common))
       (issue `(mv-nth 1 (s03-work-edge ,issue-env)))
       (post `(mv-nth 2 (s03-work-edge ,issue-env)))
       (observed `(mv-nth 0 (s03-core-effect-probe-pair ,issue-env ,issue ,post)))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (op `(car ,tx))
       (args `(cadr ,tx))
       (vector `(s260-port-values (s260-operand-outputs) ,observed))
       (words `(take (s260-operation-arity ,op) ,vector))
       (exponential-words `(take 1 ,vector))
       (witness `(s03-each-numbered-issued-argument-matches-p-witness ,args ,exponential-words :lut ,observed))
       (boundary
        `((member-equal pc '(48 76))
          (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s14-progress-domain ,entry) (equal (s03-pre-head-saved-cursor prior) ,entry)
          (consp (acl2::tp-get :plan sampled))
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" ,fetch) 0)
          (s03-exponential-response-safe-p ,fetch)
          (equal (car request-pin) 1) (equal (s03-head-contact "cancel" ,request) 0)
          (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" ,issue) 0))))
    `(progn
       (local (defthmd s03-the-reached-exponential-reference-transaction-has-a-direct-and-an-indexed-argument
         (implies (and ,@boundary)
           (and (equal ,op :lut) (true-listp ,args) (equal (len ,args) 2)
                (implies (and (natp arg) (< arg (len ,args)))
                  (s03-reference-argument-pair-p (nth arg ,args)))))
         :hints (("Goal"
                  :use ((:instance s03-the-sampled-exponential-sites-use-the-single-named-accumulator-operand (age 0))
                        (:instance s03-the-pre-head-issue-argument-shape-matches-the-direct-port-count-and-indexed-response
                                   (rom ,rom) (age 0)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p
                                               acl2::s03-sampled-decoded-transaction acl2::tp-transaction car-cons cdr-cons
                                               (:e member-equal) (:e s260-operation-arity) (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-exponential-observer-reads-its-direct-accumulator-and-looked-up-value
         (implies (and ,@boundary (natp arg) (< arg (len ,args)))
           (and (s03-reference-argument-pair-p (nth arg ,args))
                (equal (s03-observed-argument-word-at-index arg ,words ,op ,observed)
                       (cadr (nth arg ,args)))))
         :hints (("Goal"
                  :cases ((equal arg 0) (equal arg 1))
                  :use (s03-the-reached-exponential-reference-transaction-has-a-direct-and-an-indexed-argument
                        s03-the-observed-exponential-response-is-the-exact-final-sampled-reference-issue-word
                        (:instance s03-the-sampled-exponential-sites-use-the-single-named-accumulator-operand (age 0))
                        (:instance s03-the-numbered-scalar-or-scratch-argument-is-the-value-in-the-actual-issue-observer
                                   (arg 0) (wait-pin request-pin))
                        (:instance s03-in-range-observer-words-come-directly-from-the-measured-operand-vector
                                   (arg 0) (arity 1) (words ,vector) (op ,op) (pre ,observed))
                        (:instance s03-the-second-observed-exponential-argument-is-its-lookup-response
                                   (words ,vector) (pre ,observed)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-scalar-bank-row
                                               natp nth car-cons cdr-cons (:e assoc-equal) (:e zp) (:e equal) (:e <)
                                               (:e binary-+) (:e len) (:e s260-operation-arity))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-observed-lut-matches-each-numbered-argument
         (implies (and ,@boundary)
           (s03-each-numbered-issued-argument-matches-p ,args ,exponential-words :lut ,observed))
         :hints (("Goal"
                  :use ((:instance s03-the-reached-exponential-reference-transaction-has-a-direct-and-an-indexed-argument
                                   (arg ,witness))
                        (:instance s03-the-exponential-observer-reads-its-direct-accumulator-and-looked-up-value
                                   (arg ,witness)))
                  :expand ((s03-each-numbered-issued-argument-matches-p ,args ,exponential-words :lut ,observed))
                  :in-theory (union-theories '((:e s260-operation-arity)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-exponential-issue-observer-reads-the-exact-accumulator-and-indexed-response
         (implies (and ,@boundary)
           (s03-issued-word-matches-each-reference-argument-p ,args ,words ,op ,observed))
         :hints (("Goal"
                  :use (s03-the-reached-exponential-reference-transaction-has-a-direct-and-an-indexed-argument
                        s03-the-observed-lut-matches-each-numbered-argument
                        (:instance s03-numbered-observed-word-agreement-covers-the-complete-issued-argument-list
                                   (args ,args) (words ,exponential-words) (op :lut) (pre ,observed)))
                  :in-theory (union-theories '((:e s260-operation-arity)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
