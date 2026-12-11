(in-package "SV")
(include-book "source-sampled-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-terminal-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-terminal-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-fresh-sample-advances-the-generator-by-the-same-fixed-update
  (equal (acl2::ts-fresh-sample rom tape rng)
         (list (car (acl2::ts-fresh-sample rom tape rng)) (acl2::ts-advance rng)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-fresh-sample acl2::ts-sample car-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-terminal-reference-cycle-needs-only-the-fresh-token-equality
  (let* ((prefix (acl2::tp-get :prefix sampled)) (mass (acl2::tp-get :row-data sampled))
         (target (acl2::tp-get :target sampled)) (selected (acl2::tp-get :selected sampled))
         (token (if (acl2::ts-cdf-cross-p prefix mass target) 511 selected))
         (events (mv-nth 1 (acl2::ts-cycle pins edge rom sampled)))
         (commit (mv-nth 2 (acl2::ts-cycle pins edge rom sampled)))
         (sample (acl2::ts-fresh-sample rom (acl2::tp-get :tape sampled) (acl2::tp-get :rng sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (equal (acl2::tp-get :phase sampled) :cross) (equal (acl2::tp-get :row sampled) 511)
                  (natp prefix) (integerp mass) (natp target) (natp selected))
      (and (acl2::tp-v2-effects-okp events events)
           (iff (equal (acl2::ts-fresh-sample rom (car commit) (cadr commit)) (cddr commit))
                (equal (car sample) token)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-reference-cdf-clock-at-the-last-row-commits-the-token-and-advances-the-generator
                            (acl2::rom rom) (acl2::sampled sampled))
                 (:instance acl2::s03-active-released-reference-pin-clock-without-clear-emits-the-sampler-operations
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled))
                 (:instance s03-a-fresh-sample-advances-the-generator-by-the-same-fixed-update
                            (tape (acl2::tp-get :tape sampled)) (rng (acl2::tp-get :rng sampled))))
           :in-theory (union-theories '(acl2::tp-v2-effects-okp acl2::tp-v2-read-batch-p
                                        mv-nth car-cons cdr-cons cons-equal
                                        (:e zp) (:e binary-+) (:e eq) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-decoding-the-reference-transmit-pin-preserves-its-binary-value
  (equal (s260-pin-word (acl2::tp-tx-pin tx) 1 nil) (acl2::tp-tx-pin tx))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-tx-pin (:e s260-pin-word))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-final-generator-input-vector-identifies-the-released-terminal-cdf-controls
  (implies (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                  (list 1 0 0 payload 9 511 seed-lo seed-hi lo hi))
    (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
         (equal (s260-pin '("sampler" . "phase") pre) 9)
         (equal (s260-pin '("sampler" . "row") pre) 511)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin cons-equal car-cons cdr-cons)
                           (svex-env-lookup))))))

(defthmd s03-the-terminal-observed-clock-matches-the-service-contract-when-the-cdf-selects-the-fresh-token
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       ((mv next record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference-next events commit) (acl2::ts-cycle pins edge rom sampled))
       (receiver (s03-receiver-state prior))
       (tape (acl2::tp-get :tape sampled))
       (prefix (acl2::tp-get :prefix sampled)) (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled)) (selected (acl2::tp-get :selected sampled))
       (rng (acl2::tp-get :rng sampled))
       (token (if (acl2::ts-cdf-cross-p prefix mass target) 511 selected))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (equal (car ghost) (acl2::tp-get :owner sampled))
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin "length" pre) (len tape)) (unsigned-byte-p 8 (len tape))
                  (s03-physical-packet-header-state-p configured (acl2::tp-get :partial sampled)
                    (acl2::tp-get :wait sampled) (len tape)
                    core-busy sampler-busy (s260-pin "done" pre) (s260-pin "winner" pre))
                  (equal rng (list lo hi))
                  (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower)
                  (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                         (list 1 0 0 (4vec upper lower) 9 511 seed-lo seed-hi lo hi))
                  (equal (car (acl2::ts-fresh-sample rom tape rng)) token))
      (and (s03-sampled-clock-record-agrees-p rom record reference-next events commit)
           (equal ghost-next nil)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference-next)))))
  :hints (("Goal"
           :use (s03-the-terminal-reference-cycle-needs-only-the-fresh-token-equality
                 s03-the-terminal-source-service-record-has-the-ordered-effects-of-the-reference-cycle
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                 (:instance s03-the-final-generator-input-vector-identifies-the-released-terminal-cdf-controls
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))) (payload (4vec upper lower)))
                 (:instance s03-the-terminal-physical-cdf-clock-starts-the-reference-token-frame
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge s03-sampled-clock-record-agrees-p
                                        s03-cdf-physical-fields-match-reference-p unsigned-byte-p
                                        integer-range-p natp s03-decoding-the-reference-transmit-pin-preserves-its-binary-value
                                        (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
