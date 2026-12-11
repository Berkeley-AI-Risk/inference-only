(in-package "SV")
(include-book "source-sampled-pre-head-iterative-hold-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-service-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-service-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-read-batch-matches-its-identical-read-sequence
  (implies (acl2::tp-v2-read-batch-p effects)
    (acl2::tp-v2-match-reads effects effects seen))
  :hints (("Goal" :induct (acl2::tp-v2-match-reads effects effects seen)
           :in-theory (enable acl2::tp-v2-read-batch-p acl2::tp-v2-match-reads)))))

(local (defthmd s03-same-core-effects-always-match-v2
  (acl2::tp-v2-effects-okp effects effects)
  :hints (("Goal"
           :use ((:instance s03-a-read-batch-matches-its-identical-read-sequence (seen nil)))
           :in-theory (union-theories '(acl2::tp-v2-effects-okp) (theory 'minimal-theory))))))

(defthmd stories260k-fit03-an-iterative-hold-service-clock-matches-the-reference-and-keeps-the-working-state-related
  (b* ((rom (acl2::stories260k-fixed-rom))
       (common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       ((mv & record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv service-next events commit) (acl2::ts-cycle pins edge rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled marks))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit))
       (owner (acl2::tp-get :owner sampled))
       (other (if (equal engine :root) :divider :root))
       (other-regs (s03-iterative-engine-saved other prior))
       (configured (mv-nth 1 (s03-configured-source-edge prior pins common)))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       (tx-word (s03-reference-transmit-word (s03-transmit-command pre)))
       (tx-after (s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor tx-word)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (consp (acl2::tp-get :plan sampled))
                  (member-equal engine '(:root :divider)) (natp age) (<= 3 age) (< age 127)
                  (equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine))
                  (s03-typed-idle-engine-p engine idle) (s03-typed-idle-engine-p other other-regs)
                  (s03-iterative-slot-operand-domain-p engine x d)
                  (equal (s03-iterative-engine-saved engine prior)
                         (s03-iterative-slot-registers engine age x d idle))
                  (equal (car pins) 1) (bitp (cadr pins))
                  (equal (car ghost) owner) (equal (car (s03-service-sampler-state prior)) 0)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length 1 0 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil))
      (and (s03-sampled-clock-record-agrees-p rom record service-next events commit)
           (s03-sampled-pre-head-memory-matches-p next rom service-next greedy-next tail
                                                (car cache) (cadr cache) marks-next)
           (equal (s03-pre-head-saved-cursor next) after) (s14-progress-domain after)
           (equal (s03-iterative-engine-saved engine next)
                  (s03-iterative-slot-registers engine (1+ age) x d idle))
           (equal (s03-iterative-engine-saved other next) other-regs)
           (s14-rxp (s03-receiver-state next))
           (equal (s14-rx-decode (s03-receiver-state next)) (acl2::tp-get :rx service-next))
           (s03-saved-transmit-state-matches-reference-p next tx-after (acl2::tp-get :tx service-next)))))
  :hints (("Goal"
           :cases ((equal engine :root))
           :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                            (common (s260-source-configuration)) (core-busy 1) (sampler-busy 0) (done 0))
                 (:instance s03-a-released-iterative-clock-advances-the-selected-engine-and-holds-the-other-idle-engine
                            (common (s260-source-configuration)))
                 (:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-the-released-iterative-hold-clock-matches-the-empty-reference-core-effect
                            (earlier-reads (cadr ghost)))
                 (:instance s03-same-core-effects-always-match-v2
                            (effects (mv-nth 1 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled))))
                 (:instance stories260k-fit03-an-active-pre-head-service-clock-with-matched-core-effects-matches-its-service-record
                            (rom (acl2::stories260k-fixed-rom)))
                 stories260k-fit03-a-released-service-clock-with-correct-retirement-preserves-the-sampled-memory-invariant)
           :in-theory (union-theories '(s03-iterative-clock-issue-operands-match-p s03-iterative-opcode
                                        s03-sampled-pre-head-memory-matches-p member-equal (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
