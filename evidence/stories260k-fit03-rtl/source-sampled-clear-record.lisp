(in-package "SV")
(include-book "source-sampled-clear-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-clearing-sampler-command-vector-measures-released-reset-and-clear
  (implies (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                  (list 1 1 settings payload phase row seed-lo seed-hi lo hi))
    (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 1)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin cons-equal car-cons cdr-cons)
                           (svex-env-lookup))))))

(local (defthmd s03-a-clearing-source-clock-has-no-sampler-score-effect
  (let ((env (s03-source-edge-environment prior pins common)))
    (implies (equal (s260-pin "clear" (mv-nth 1 (s03-work-edge env))) 1)
      (equal (s03-sampler-observed-score-effects prior pins common owner) nil)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("clear")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-sampler-observed-score-effects s03-configured-source-edge
                                        s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e s03-known-measured-paths-p) (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-physical-clear-record-invalidates-and-rewinds-without-other-effects
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (and (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                         (list 1 1 settings payload phase row seed-lo seed-hi lo hi)))
      (and (equal (cadr record) (list (list :invalidate edge) (list :rewind edge (list seed-lo seed-hi))))
           (equal ghost-next nil))))
  :hints (("Goal"
           :use ((:instance s03-the-clearing-sampler-command-vector-measures-released-reset-and-clear
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 (:instance s03-an-accepted-physical-clear-emits-no-observed-core-or-tape-work
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (owner (car ghost)) (earlier-reads (cadr ghost)))
                 (:instance s03-a-clearing-source-clock-has-no-sampler-score-effect
                            (common (s260-source-configuration)) (owner (car ghost)))
                 (:instance s03-the-released-source-clear-restores-the-configured-generator-in-the-record-and-saved-state
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge s03-observe-sampled-source-edge
                                        s03-observed-sampler-command-effects s03-observed-sampler-phase-effects
                                        s03-sampled-observer-next-ownership s260-effect-rows
                                        binary-append mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-reference-clear-cycle-matches-its-ordered-invalidate-and-rewind-pair
  (b* ((rng (acl2::ts-initial (acl2::tp-get :seed sampled)))
       (events (list (list :invalidate edge) (list :rewind edge rng))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled))
                  (acl2::s03-sampled-reference-receives-clear-p sampled))
      (and (equal (mv-nth 1 (acl2::ts-cycle pins edge rom sampled)) events)
           (equal (mv-nth 2 (acl2::ts-cycle pins edge rom sampled)) nil)
           (acl2::tp-v2-effects-okp events events))))
  :hints (("Goal"
           :use ((:instance acl2::s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)))
           :in-theory (union-theories '(acl2::tp-v2-effects-okp acl2::tp-v2-read-batch-p
                                        mv-nth car-cons cdr-cons endp (:e equal) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-clear-reply-pin-decodes-without-changing-its-binary-value
  (equal (s260-pin-word (acl2::tp-tx-pin tx) 1 nil) (acl2::tp-tx-pin tx))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-tx-pin (:e s260-pin-word))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-clear-clock-observer-matches-the-released-reference-edge-and-starts-the-reply
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       ((mv next record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv ref-next ref-effects commit) (acl2::ts-cycle pins edge rom sampled))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (ref-wait (acl2::tp-get :wait sampled))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled))
                  (acl2::s03-sampled-reference-receives-clear-p sampled)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (s03-physical-packet-header-state-p configured partial physical-wait length
                                                     core-busy sampler-busy (s260-pin "done" pre) winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait ref-wait))
                  (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (equal (list seed-lo seed-hi) (acl2::ts-initial (acl2::tp-get :seed sampled)))
                  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                         (list 1 1 settings payload phase row seed-lo seed-hi lo hi)))
      (and (s03-sampled-clock-record-agrees-p rom record ref-next ref-effects commit)
           (equal ghost-next nil)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx ref-next)))))
  :hints (("Goal"
           :use (s03-the-physical-clear-record-invalidates-and-rewinds-without-other-effects
                 s03-the-reference-clear-cycle-matches-its-ordered-invalidate-and-rewind-pair
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                 (:instance s03-the-clearing-sampler-command-vector-measures-released-reset-and-clear
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 (:instance s03-the-reference-clear-command-drives-the-actual-serial-reply-and-cancels-the-source
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge s03-sampled-clock-record-agrees-p
                                        s03-the-clear-reply-pin-decodes-without-changing-its-binary-value (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
