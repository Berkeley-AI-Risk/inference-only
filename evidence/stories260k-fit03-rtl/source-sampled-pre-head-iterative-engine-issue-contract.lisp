(in-package "SV")
(include-book "source-sampled-pre-head-iterative-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-domain"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-slot-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-iterative-engine-uses-its-idle-layout-before-the-issue-edge
  (equal (s03-iterative-slot-registers engine 2 x d idle) idle)
  :hints (("Goal"
           :in-theory (union-theories '(s03-iterative-slot-registers s14-root-slot-state s14-div-slot-state
                                        (:e <) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd stories260k-fit03-the-released-iterative-issue-drives-the-exact-sampled-engine-operands
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (engine (if (equal code 11) :root :divider))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (words (s03-sampled-iterative-operand-words tx)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-equal code '(9 11))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (equal code (s03-iterative-opcode engine))
           (s03-iterative-slot-operand-domain-p engine (car words) (cadr words))
           (s03-iterative-clock-issue-operands-match-p engine 2 issue (car words) (cadr words)))))
  :hints (("Goal"
           :use (s03-the-actual-iterative-issue-receives-both-defined-sampled-input-words
                 (:instance s03-the-reached-sampled-iterative-transaction-supplies-the-fitted-operand-domain
                            (age 0))
                 (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                            (age 0) (rom (acl2::stories260k-fixed-rom))
                            (common (s260-source-configuration)) (pin fetch-pin)))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-iterative-opcode
                                        s03-iterative-clock-issue-operands-match-p s03-iterative-slot-operand-domain-p
                                        member-equal (:e nth) (:e equal) (:e <) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
