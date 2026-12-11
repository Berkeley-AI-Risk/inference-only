(in-package "SV")
(include-book "source-sampled-pre-head-simple-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-simple-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-simple-opcodes-all-require-a-numbered-operand
  (implies (member-equal code '(0 3 4 8 10 12 13))
    (posp (s03-simple-issue-argument-count (nth code *s14-operation-order*))))
  :hints (("Goal" :in-theory (enable s03-simple-issue-argument-count)))))

(defthm stories260k-fit03-a-released-simple-instruction-after-tape-intake-retires-its-sampled-reference-value
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       ((mv & retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (posp pc) (< pc 98)
                  (member-equal code '(0 3 4 8 10 12 13))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (equal (len hold-pins) 4) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) (loghead 64 (cadddr tx))))))
  :hints (("Goal"
           :use ((:instance s03-the-simple-opcodes-all-require-a-numbered-operand
                            (code (car (s14-progress-decode pc pos))))
                 (:instance s03-the-two-released-intake-clocks-leave-the-original-transaction-ready-to-issue
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                            (age 0) (rom (acl2::stories260k-fixed-rom))
                            (common (s260-source-configuration)) (pin fetch-pin))
                 stories260k-fit03-the-released-simple-instruction-issues-the-sampled-reference-operands
                 (:instance stories260k-fit03-a-released-simple-slot-with-matching-operands-retires-the-active-sampled-reference-value
                            (rom (acl2::stories260k-fixed-rom)) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration)))))
                            (sampled (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom)
                                      (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))))
                            (greedy (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom)
                                      (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy)))))
                            (shadow (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom)
                                           (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy))
                                           (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty))
                                           (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty)))))
                            (dirty (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom)
                                           (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy))
                                           (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty))
                                           (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty)))))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        natp posp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
