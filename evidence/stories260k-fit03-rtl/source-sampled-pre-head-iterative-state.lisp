(in-package "SV")
(include-book "source-sampled-pre-head-iterative-prefix-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-retirement-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-first-iterative-argument-is-the-zero-numbered-argument
  (equal (nth 0 args) (car args))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-released-iterative-slot-operands-yield-the-reference-transaction-value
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
      (equal (s03-iterative-retirement-reference-value engine (car words) (cadr words)) (cadddr tx))))
  :hints (("Goal"
           :use ((:instance s03-a-required-iterative-issue-word-encodes-the-exact-sampled-reference-operand (arg 0))
                 (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                            (age 0) (rom (acl2::stories260k-fixed-rom))
                            (common (s260-source-configuration)) (pin fetch-pin))
                 (:instance s03-the-sampled-iterative-transaction-value-uses-the-physical-slot-operands
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p s03-signed-issue-word-agrees-p
                                          s03-iterative-issue-argument-count member-equal
                                          s03-the-first-iterative-argument-is-the-zero-numbered-argument
                                          (:e nth) (:e equal) (:e natp) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm stories260k-fit03-the-completed-iterative-slot-preserves-the-sampled-memory-and-idle-engines
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       ((mv next retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (frame (s03-pre-head-source-and-reference-after-pins
               (list* fetch-pin wait-pin issue-pin hold-pins) prior rom sampled greedy shadow dirty 0))
       (sampled-before (cadr frame))
       (greedy-before (caddr frame))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled-before))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy-before))
       (cache (acl2::m5d-cache-shadow-step rom greedy-before (cadddr frame) (nth 4 frame)))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled-before marks)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-equal code '(9 11))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (equal (len hold-pins) 124) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) (loghead 64 (cadddr tx)))
           (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
                                                 (car cache) (cadr cache) marks-next)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks-next)
           (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root next))
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :use (s03-the-matched-iterative-fetch-through-hold-preserves-the-numbered-reference-transaction
                 s03-the-released-iterative-slot-operands-yield-the-reference-transaction-value
                 (:instance s03-a-matched-iterative-store-preserves-the-sampled-memory-invariant-and-restores-both-engines
                            (rom (acl2::stories260k-fixed-rom)) (pin retire-pin)
                            (engine (if (equal (car (s14-progress-decode pc pos)) 11) :root :divider))
                            (idle (s03-iterative-engine-saved (if (equal (car (s14-progress-decode pc pos)) 11)
                                                                  :root :divider)
                                                            prior))
                            (x (car (s03-sampled-iterative-operand-words
                                     (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))))
                            (d (cadr (s03-sampled-iterative-operand-words
                                      (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))))
                            (prior (car (s03-pre-head-source-and-reference-after-pins
                                         (list* fetch-pin wait-pin issue-pin hold-pins) prior
                                         (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (sampled (cadr (s03-pre-head-source-and-reference-after-pins
                                            (list* fetch-pin wait-pin issue-pin hold-pins) prior
                                            (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (greedy (caddr (s03-pre-head-source-and-reference-after-pins
                                            (list* fetch-pin wait-pin issue-pin hold-pins) prior
                                            (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (shadow (cadddr (s03-pre-head-source-and-reference-after-pins
                                              (list* fetch-pin wait-pin issue-pin hold-pins) prior
                                              (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (dirty (nth 4 (s03-pre-head-source-and-reference-after-pins
                                            (list* fetch-pin wait-pin issue-pin hold-pins) prior
                                            (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-iterative-opcode member-equal member-eq
                                          (:e binary-+) (:e equal) (:e <) (:e not))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
