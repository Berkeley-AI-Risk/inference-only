(in-package "SV")
(include-book "source-sampled-idle-record-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-ownership"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-start-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-transmit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-step-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/repeat" :dir :system))

(local (defthmd s03-the-measured-step-start-suppresses-pre-edge-controls-and-tape-effects
  (implies (equal (s03-measured-paths *s03-step-launch-quiet-paths* pre)
                  (repeat (len *s03-step-launch-quiet-paths*) 0))
    (and (equal (s260-pin "clear" pre) 0) (equal (s260-pin "done" pre) 0)
         (equal (s260-pin "seed_write" pre) 0) (equal (s260-pin "score_write" pre) 0)
         (equal (s260-pin '("sampler" . "phase") pre) 0)
         (equal (s260-pin '("tape_ram" . "CEA") pre) 0)))
  :hints (("Goal"
           :use ((:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-step-launch-quiet-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-step-launch-quiet-paths*) (sample pre) (path "clear"))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-step-launch-quiet-paths*) (sample pre) (path "done"))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-step-launch-quiet-paths*) (sample pre) (path "seed_write"))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-step-launch-quiet-paths*) (sample pre) (path "score_write"))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-step-launch-quiet-paths*) (sample pre) (path '("sampler" . "phase")))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-step-launch-quiet-paths*) (sample pre) (path '("tape_ram" . "CEA"))))
           :in-theory (union-theories '((:e member-equal)) (theory 'minimal-theory))))))

(local (defthmd s03-a-step-without-a-tape-enable-or-seed-write-emits-no-idle-command-effects
  (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                (equal (s260-pin "seed_write" pre) 0) (equal (s260-pin '("tape_ram" . "CEA") pre) 0))
    (and (equal (s03-observed-sampler-command-effects pre post edge) nil)
         (equal (s260-tape-row t pre post) nil)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-sampler-command-effects s260-tape-row s260-observed-lane
                                        binary-append car-cons cdr-cons (:e equal) (:e cons) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-new-physical-step-begins-with-empty-work-effects
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       ((mv & record &) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (and (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "start" pre) 1))
      (equal (cadr record) nil)))
  :hints (("Goal"
           :use ((:instance s03-an-accepted-step-launch-has-no-pre-edge-core-sampler-or-tape-work
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-measured-step-start-suppresses-pre-edge-controls-and-tape-effects
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 s03-the-parked-idle-source-clock-record-contains-only-command-and-tape-write-effects
                 (:instance s03-a-step-without-a-tape-enable-or-seed-write-emits-no-idle-command-effects
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-trained-work-edge binary-append s260-effect-rows
                                        (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-step-request-on-a-nonempty-tape-has-positive-length
  (implies (consp tape) (< 0 (len tape)))
  :hints (("Goal" :in-theory (enable len)))))

(defthm stories260k-fit03-the-decoded-physical-step-matches-the-reference-launch-record-and-ownership
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       ((mv next record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference effects commit) (acl2::ts-cycle pins edge rom sampled))
       (partial (acl2::tp-get :partial sampled))
       (tape (acl2::tp-get :tape sampled))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1)
                  (s03-service-command-state-matches-reference-p prior sampled)
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :phase sampled))
                  (consp tape) (<= (len tape) 128)
                  (acl2::s03-sampled-reference-receives-step-p sampled)
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (s03-physical-packet-header-state-p configured partial physical-wait (len tape) 0 0 0 winner)
                  (implies (equal (cadr partial) 3)
                           (equal physical-wait (acl2::tp-get :wait sampled))))
      (and (s03-sampled-clock-record-agrees-p rom record reference effects commit)
           (equal ghost-next (list edge nil))
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference)))))
  :hints (("Goal"
           :use ((:instance s03-a-step-request-on-a-nonempty-tape-has-positive-length
                            (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-released-source-step-request-launches-the-idle-core-without-a-reply
                            (common (s260-source-configuration)) (length (len (acl2::tp-get :tape sampled))))
                 (:instance s03-the-work-clock-measures-the-binary-reset-input
                            (common (s260-source-configuration)))
                 (:instance s03-an-accepted-core-launch-has-the-service-start-pin-high
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-an-accepted-physical-step-keeps-the-serializer-and-the-external-pin-idle
                            (common (s260-source-configuration)) (length (len (acl2::tp-get :tape sampled))))
                 (:instance acl2::s03-a-released-idle-step-starts-the-cached-suffix-without-a-reply-or-commit
                            (acl2::sampled sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
                 (:instance acl2::s03-the-actual-reference-step-successor-is-the-started-engine-with-its-original-tape-and-cache
                            (acl2::sampled sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                 s03-the-observer-starts-owning-the-new-step-on-the-physical-launch-clock
                 s03-the-new-physical-step-begins-with-empty-work-effects)
           :in-theory (union-theories '(s03-trained-work-edge s03-service-command-state-matches-reference-p
                                        s03-sampled-clock-record-agrees-p mv-nth car-cons cdr-cons
                                        (:e acl2::tp-v2-effects-okp) (:e acl2::tp-tx-pin) (:e s260-pin-word)
                                        (:e equal) (:e zp) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
