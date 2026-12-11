(in-package "SV")
(include-book "source-sampled-pre-head-iterative-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-domain"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-opcodes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-iterative-prefix-past-the-issue-age-needs-no-more-operand-constraints
  (implies (and (integerp age) (< 2 age))
    (s03-iterative-prefix-issue-operands-match-p pins prior common engine age x d))
  :hints (("Goal"
           :induct (s03-iterative-prefix-issue-operands-match-p pins prior common engine age x d)
           :in-theory (enable s03-iterative-prefix-issue-operands-match-p
                              s03-iterative-clock-issue-operands-match-p)))))

(local (defthmd s03-the-iterative-fetch-wait-and-issue-clocks-compose-with-the-released-hold-pins
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (pins (list* fetch-pin wait-pin issue-pin hold-pins)))
    (and (equal (len pins) (+ 3 (len hold-pins)))
         (equal (s03-service-state-after-pins pins prior common)
                (s03-service-state-after-pins hold-pins issued common))
         (implies (and (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                       (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                       (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                       (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common))
           (s03-released-uncancelled-core-pin-prefix-p pins prior common))
         (implies (s03-iterative-clock-issue-operands-match-p engine 2 issue x d)
           (s03-iterative-prefix-issue-operands-match-p pins prior common engine 0 x d))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins fetch-pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                       wait-pin common)))))
                 (:instance s03-an-iterative-prefix-past-the-issue-age-needs-no-more-operand-constraints
                            (age 3) (pins hold-pins)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                        (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                        wait-pin common)))
                                      issue-pin common))))))
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        s03-iterative-prefix-issue-operands-match-p s03-iterative-clock-issue-operands-match-p
                                        len endp car-cons cdr-cons acl2::associativity-of-+
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-iterative-prefix-age-starts-at-zero
  (equal (+ 0 3 (len hold-pins)) (+ 3 (len hold-pins)))
  :hints (("Goal" :in-theory (enable len)))))

(defthmd s03-the-matched-iterative-fetch-through-hold-preserves-the-numbered-reference-transaction
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (engine (if (equal code 11) :root :divider))
       (other (if (equal engine :root) :divider :root))
       (idle (s03-iterative-engine-saved engine prior))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (words (s03-sampled-iterative-operand-words tx))
       (pins (list* fetch-pin wait-pin issue-pin hold-pins))
       (frame (s03-pre-head-source-and-reference-after-pins pins prior rom sampled greedy shadow dirty 0))
       (sampled-before (cadr frame))
       (after-age (+ 3 (len hold-pins))))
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
                  (<= after-age 127) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common))
      (and (equal (car frame) held)
           (s03-sampled-pre-head-memory-matches-p held rom sampled-before (caddr frame) tail
                                                  (cadddr frame) (nth 4 frame) marks)
           (s03-all-marked-scalars-agree-p held (acl2::tp-get :ram sampled-before) marks)
           (equal (s03-pre-head-saved-cursor held) (list 1 0 pc after-age i j k ell pos limit))
           (s03-iterative-slot-operand-domain-p engine (car words) (cadr words))
           (equal (s03-iterative-engine-saved engine held)
                  (s03-iterative-slot-registers engine after-age (car words) (cadr words) idle))
           (equal (s03-iterative-engine-saved other held) (s03-iterative-engine-saved other prior))
           (equal (acl2::tp-get :plan sampled-before) (acl2::tp-get :plan sampled))
           (equal (acl2::s03-sampled-decoded-transaction rom sampled-before) tx))))
  :hints (("Goal"
           :use (s03-the-actual-iterative-issue-receives-both-defined-sampled-input-words
                 (:instance s03-the-reached-sampled-iterative-transaction-supplies-the-fitted-operand-domain
                            (age 0))
                 (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                            (age 0) (rom (acl2::stories260k-fixed-rom))
                            (common (s260-source-configuration)) (pin fetch-pin))
                 (:instance s03-the-iterative-fetch-wait-and-issue-clocks-compose-with-the-released-hold-pins
                            (common (s260-source-configuration))
                            (engine (if (equal (car (s14-progress-decode pc pos)) 11) :root :divider))
                            (x (car (s03-sampled-iterative-operand-words (acl2::s03-sampled-decoded-transaction
                                                                         (acl2::stories260k-fixed-rom) sampled))))
                            (d (cadr (s03-sampled-iterative-operand-words (acl2::s03-sampled-decoded-transaction
                                                                          (acl2::stories260k-fixed-rom) sampled)))))
                 (:instance stories260k-fit03-a-released-iterative-pre-retirement-prefix-preserves-the-sampled-memory-and-engine-state
                            (pins (list* fetch-pin wait-pin issue-pin hold-pins))
                            (rom (acl2::stories260k-fixed-rom)) (age 0)
                            (engine (if (equal (car (s14-progress-decode pc pos)) 11) :root :divider))
                            (idle (s03-iterative-engine-saved (if (equal (car (s14-progress-decode pc pos)) 11) :root :divider) prior))
                            (x (car (s03-sampled-iterative-operand-words (acl2::s03-sampled-decoded-transaction
                                                                         (acl2::stories260k-fixed-rom) sampled))))
                            (d (cadr (s03-sampled-iterative-operand-words (acl2::s03-sampled-decoded-transaction
                                                                          (acl2::stories260k-fixed-rom) sampled))))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-iterative-opcode
                                        s03-iterative-clock-issue-operands-match-p s03-iterative-slot-operand-domain-p
                                        s03-an-iterative-slot-starts-at-its-idle-registers
                                        s03-the-iterative-prefix-age-starts-at-zero member-equal
                                        (:e nth) (:e equal) (:e <) (:e binary-+) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
