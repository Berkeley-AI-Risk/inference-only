(in-package "SV")
(include-book "source-sampled-pre-head-observed-issue-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-issue-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-released-noniterative-pre-head-issue-matches-the-sampled-reference-given-the-measured-arguments
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 2 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (owner (acl2::tp-get :owner sampled))
       (op (car tx))
       (args (cadr tx))
       (roles (cadr (nth pc *s260-mux-roles*)))
       (words (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) observed-pre))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (s03-operand-roles-read-their-numbered-reference-arguments-p roles args earlier-reads)
                  (s03-issued-word-matches-each-reference-argument-p args words op observed-pre))
      (and (equal (mv-nth 1 (s03-observed-core-edge prior pin owner earlier-reads))
                  (mv-nth 1 (acl2::ts-core-clock rom sampled)))
           (equal (mv-nth 2 (s03-observed-core-edge prior pin owner earlier-reads)) nil))))
  :hints (("Goal"
           :use ((:instance s03-the-released-fast-pre-head-issue-is-on-the-one-reference-operation-class
                            (owner (acl2::tp-get :owner sampled)) (args nil) (dst nil))
                 (:instance s03-the-released-pre-head-issue-observer-decodes-the-current-sampled-reference-opcode
                            (age 2))
                 s03-the-observed-pre-head-issue-record-matches-the-sampled-reference-instruction)
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
