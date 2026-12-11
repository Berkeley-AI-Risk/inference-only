(in-package "SV")
(include-book "source-sampled-idle-record-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-core-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/list-fix" :dir :system))

(defund s03-released-clock-has-only-core-work-p (pre)
  (and (equal (s260-pin "rst_n" pre) 1)
       (equal (s260-pin "clear" pre) 0)
       (equal (s260-pin "seed_write" pre) 0)
       (equal (s260-pin "score_write" pre) 0)
       (equal (s260-pin '("sampler" . "phase") pre) 0)
       (equal (s260-pin '("tape_ram" . "CEA") pre) 0)))

(local (defthmd s03-quiet-control-phase-and-tape-contacts-emit-no-noncore-effects
  (implies (s03-released-clock-has-only-core-work-p pre)
    (and (equal (s03-observed-sampler-command-effects pre post edge) nil)
         (equal (s03-observed-sampler-phase-effects pre post owner) nil)
         (equal (s260-tape-row t pre post) nil)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-released-clock-has-only-core-work-p s03-observed-sampler-command-effects
                                        s03-observed-sampler-phase-effects s03-sampler-effect-word s260-tape-row
                                        s260-observed-lane binary-append (:e s260-pin-word) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-sampled-clock-with-quiet-side-ports-emits-no-observed-score-effects
  (let ((env (s03-source-edge-environment prior pins common)))
    (implies (s03-released-clock-has-only-core-work-p (mv-nth 1 (s03-work-edge env)))
      (equal (s03-sampler-observed-score-effects prior pins common owner) nil)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("score_write")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-released-clock-has-only-core-work-p
                                        s03-sampler-observed-score-effects s03-configured-source-edge
                                        s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e s03-known-measured-paths-p) (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-observed-access-effects-form-a-proper-list
  (true-listp (s260-effect-rows kind owner rows))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(s260-effect-rows len true-listp endp car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthm s03-observed-engine-effects-form-a-proper-list
  (true-listp (s260-issue-events classes owner op args dst))
  :hints (("Goal" :induct (len classes)
           :in-theory (union-theories '(s260-issue-events len true-listp endp
                                        car-cons cdr-cons (:e consp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-appending-no-write-or-sampler-effects-preserves-the-core-list
  (equal (append (car (s03-core-effect-observation pre post owner earlier-reads)) nil)
         (car (s03-core-effect-observation pre post owner earlier-reads)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-observation s03-observed-access-effects-form-a-proper-list
                                        s03-observed-engine-effects-form-a-proper-list acl2::append-of-nil
                                        acl2::true-listp-of-append acl2::list-fix-when-true-listp
                                        mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-core-observer-tape-write-projection-is-the-physical-tape-write-row
  (equal (mv-nth 2 (s03-core-effect-observation pre post owner earlier-reads))
         (s260-tape-row t pre post))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-observation mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-released-observer-with-quiet-service-ports-reports-only-the-measured-core-effects
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       ((mv & record &) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (s03-released-clock-has-only-core-work-p pre)
      (equal (cadr record)
             (mv-nth 1 (s03-observed-core-edge prior pins (car ghost) (cadr ghost))))))
  :hints (("Goal"
           :use ((:instance s03-quiet-control-phase-and-tape-contacts-emit-no-noncore-effects
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins))) (owner (car ghost)))
                 (:instance s03-a-sampled-clock-with-quiet-side-ports-emits-no-observed-score-effects
                            (common (s260-source-configuration)) (owner (car ghost)))
                 (:instance s03-the-core-observer-tape-write-row-is-the-original-service-tape-write-row
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-observe-sampled-source-edge s03-observed-core-edge s03-trained-work-edge
                                        s03-appending-no-write-or-sampler-effects-preserves-the-core-list
                                        s03-the-core-observer-tape-write-projection-is-the-physical-tape-write-row
                                        binary-append s260-effect-rows mv-nth car-cons cdr-cons
                                        (:e endp) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-an-active-released-service-clock-with-quiet-side-ports-matches-its-core-and-idle-uart
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv & record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv next events commit) (acl2::ts-cycle pins edge rom sampled))
       (owner (acl2::tp-get :owner sampled)))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled))
                  (consp (acl2::tp-get :plan sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (equal (car ghost) owner) (s03-released-clock-has-only-core-work-p pre)
                  (equal (s260-pin-word (s260-pin "uart_tx" post) 1 nil) 1)
                  (acl2::tp-v2-effects-okp (mv-nth 1 (acl2::ts-core-clock rom sampled))
                    (mv-nth 1 (s03-observed-core-edge prior pins owner (cadr ghost)))))
      (s03-sampled-clock-record-agrees-p rom record next events commit)))
  :hints (("Goal"
           :use (s03-the-released-observer-with-quiet-service-ports-reports-only-the-measured-core-effects
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                 (:instance acl2::s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                            (acl2::rom rom) (acl2::s sampled) (acl2::pins pins) (acl2::edge edge) (acl2::field :tx))
                 (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                            (acl2::rom rom) (acl2::s sampled) (acl2::pins pins) (acl2::edge edge)))
           :in-theory (union-theories '(s03-sampled-clock-record-agrees-p s03-trained-work-edge
                                        (:e acl2::tp-tx-pin) (:e member-equal) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
