(in-package "SV")
(include-book "source-sampled-pre-head-fast-issue-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-service-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-exactly-matched-issued-reads-pass-the-reference-ordered-read-check
  (implies (acl2::tp-v2-read-batch-p effects)
    (acl2::tp-v2-match-reads effects effects seen))
  :hints (("Goal" :induct (acl2::tp-v2-match-reads effects effects seen)
           :in-theory (enable acl2::tp-v2-read-batch-p acl2::tp-v2-match-reads)))))

(local (defthmd s03-identical-issue-effects-pass-the-reference-effect-check
  (acl2::tp-v2-effects-okp effects effects)
  :hints (("Goal"
           :use ((:instance s03-exactly-matched-issued-reads-pass-the-reference-ordered-read-check (seen nil)))
           :in-theory (union-theories '(acl2::tp-v2-effects-okp) (theory 'minimal-theory))))))

(defthmd stories260k-fit03-a-noniterative-issue-matches-the-sampled-service-record-and-uart
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv next pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       ((mv & record &) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv reference-next events commit) (acl2::ts-cycle pin edge rom sampled))
       (cursor (list 1 0 pc 2 i j k ell pos limit))
       (configured (mv-nth 1 (s03-configured-source-edge prior pin common)))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (op (car tx))
       (args (cadr tx))
       (roles (cadr (nth pc *s260-mux-roles*)))
       (words (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) observed-pre)))
       (tx-word (s03-reference-transmit-word (s03-transmit-command pre)))
       (tx-after (s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor tx-word)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (equal (car pin) 1) (bitp (cadr pin))
                  (equal (car ghost) (acl2::tp-get :owner sampled))
                  (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length 1 0 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
                  (s03-operand-roles-read-their-numbered-reference-arguments-p roles args (cadr ghost))
                  (s03-issued-word-matches-each-reference-argument-p args words op observed-pre))
      (and (s03-sampled-clock-record-agrees-p rom record reference-next events commit)
           (s14-rxp (s03-receiver-state next))
           (equal (s14-rx-decode (s03-receiver-state next)) (acl2::tp-get :rx reference-next))
           (s03-saved-transmit-state-matches-reference-p next tx-after (acl2::tp-get :tx reference-next)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                            (pins pin) (common (s260-source-configuration)) (core-busy 1) (sampler-busy 0) (done 0))
                 (:instance s03-the-released-noniterative-pre-head-issue-matches-the-sampled-reference-given-the-measured-arguments
                            (earlier-reads (cadr ghost)))
                 (:instance s03-identical-issue-effects-pass-the-reference-effect-check
                            (effects (mv-nth 1 (acl2::ts-core-clock rom sampled))))
                 (:instance stories260k-fit03-an-active-pre-head-service-clock-with-matched-core-effects-matches-its-service-record
                            (pins pin) (age 2)))
           :in-theory (union-theories '((:e equal) (:e <)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
