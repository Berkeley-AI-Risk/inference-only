(in-package "SV")
(include-book "source-sampled-pre-head-observed-issue-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-physical-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-selected-iterative-engine-code-decodes-to-its-reference-operation
  (implies (member-eq engine '(:root :divider))
    (equal (nth (s03-iterative-opcode engine) *s14-operation-order*)
           (if (equal engine :root) :isqrt :div)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-iterative-opcode member-equal
                                        (:e nth) (:e equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-released-iterative-pre-head-issue-matches-the-sampled-reference-given-the-measured-arguments
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 2 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (owner (acl2::tp-get :owner sampled))
       (op (car tx))
       (args (cadr tx))
       (roles (cadr (nth pc *s260-mux-roles*)))
       (words (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) observed-pre)))
       (other (if (equal engine :root) :divider :root)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (member-eq engine '(:root :divider))
                  (equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine))
                  (s03-typed-idle-engine-p engine idle)
                  (s03-typed-idle-engine-p other (s03-iterative-engine-saved other prior))
                  (s03-iterative-slot-operand-domain-p engine x d)
                  (equal (s03-iterative-engine-saved engine prior)
                         (s03-iterative-slot-registers engine 2 x d idle))
                  (s03-iterative-clock-issue-operands-match-p engine 2 pre x d)
                  (s03-operand-roles-read-their-numbered-reference-arguments-p roles args earlier-reads)
                  (s03-issued-word-matches-each-reference-argument-p args words op observed-pre))
      (and (equal (mv-nth 1 (s03-observed-core-edge prior pin owner earlier-reads))
                  (mv-nth 1 (acl2::ts-core-clock rom sampled)))
           (equal (mv-nth 2 (s03-observed-core-edge prior pin owner earlier-reads)) nil))))
  :hints (("Goal"
           :use ((:instance s03-the-released-iterative-slot-observes-only-its-selected-engine-at-the-actual-issue-clock
                            (age 2) (owner (acl2::tp-get :owner sampled)) (args nil) (dst nil))
                 (:instance s03-the-released-pre-head-issue-observer-decodes-the-current-sampled-reference-opcode
                            (age 2))
                 (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                            (age 2) (common (s260-source-configuration)))
                 s03-a-selected-iterative-engine-code-decodes-to-its-reference-operation
                 s03-the-observed-pre-head-issue-record-matches-the-sampled-reference-instruction)
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
