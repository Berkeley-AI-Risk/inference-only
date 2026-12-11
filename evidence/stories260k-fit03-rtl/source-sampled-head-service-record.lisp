(in-package "SV")
(include-book "source-sampled-idle-record-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-core-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/list-fix" :dir :system))

(defund s03-released-head-has-only-core-and-score-work-p (pre)
  (and (equal (s260-pin "rst_n" pre) 1)
       (equal (s260-pin "clear" pre) 0)
       (equal (s260-pin "seed_write" pre) 0)
       (equal (s260-pin '("sampler" . "phase") pre) 0)
       (equal (s260-pin '("tape_ram" . "CEA") pre) 0)))

(local (defthmd s03-head-quiet-command-sampler-and-tape-contacts-leave-only-core-and-score-observations
  (implies (s03-released-head-has-only-core-and-score-work-p pre)
    (and (equal (s03-observed-sampler-command-effects pre post edge) nil)
         (equal (s03-observed-sampler-phase-effects pre post owner) nil)
         (equal (s260-tape-row t pre post) nil)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-released-head-has-only-core-and-score-work-p
                                        s03-observed-sampler-command-effects s03-observed-sampler-phase-effects
                                        s03-sampler-effect-word s260-tape-row s260-observed-lane
                                        binary-append (:e s260-pin-word) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-appending-no-following-effects-preserves-the-physical-score-events
  (equal (append (s03-sampler-observed-score-effects prior pins common owner) nil)
         (s03-sampler-observed-score-effects prior pins common owner))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampler-observed-score-effects
                                        acl2::append-of-nil acl2::list-fix-when-true-listp
                                        true-listp car-cons cdr-cons (:e true-listp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-observed-head-core-tape-write-projection-is-the-physical-write-row
  (equal (mv-nth 2 (s03-core-effect-observation pre post owner earlier-reads))
         (s260-tape-row t pre post))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-observation mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-released-head-observer-reports-core-effects-followed-by-the-physical-score-effects
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-trained-work-edge prior pins))
       ((mv & record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       (owner (car ghost)))
    (implies (s03-released-head-has-only-core-and-score-work-p pre)
      (equal (cadr record)
             (append (mv-nth 1 (s03-observed-core-edge prior pins owner (cadr ghost)))
                     (s03-sampler-observed-score-effects prior pins common owner)))))
  :hints (("Goal"
           :use ((:instance s03-head-quiet-command-sampler-and-tape-contacts-leave-only-core-and-score-observations
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins))) (owner (car ghost)))
                 (:instance s03-the-core-observer-tape-write-row-is-the-original-service-tape-write-row
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (post (mv-nth 2 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-observe-sampled-source-edge s03-observed-core-edge s03-trained-work-edge
                                        s03-appending-no-following-effects-preserves-the-physical-score-events
                                        s03-the-observed-head-core-tape-write-projection-is-the-physical-write-row
                                        binary-append s260-effect-rows mv-nth car-cons cdr-cons
                                        (:e endp) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-a-live-head-clock-with-matched-core-and-score-effects-matches-the-service-record
  (b* (((mv & pre post) (s03-trained-work-edge prior pins))
       ((mv & record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv next effects commit) (acl2::ts-cycle pins edge rom reference))
       (owner (acl2::tp-get :owner reference))
       (head-effects
         (append (mv-nth 1 (s03-observed-core-edge prior pins owner (cadr ghost)))
                 (s03-sampler-observed-score-effects prior pins (s260-source-configuration) owner))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx reference))
                  (consp (acl2::tp-get :plan reference))
                  (not (acl2::s03-sampled-reference-receives-clear-p reference))
                  (equal (car ghost) owner) (s03-released-head-has-only-core-and-score-work-p pre)
                  (equal (s260-pin-word (s260-pin "uart_tx" post) 1 nil) 1)
                  (acl2::tp-v2-effects-okp (mv-nth 1 (acl2::ts-core-clock rom reference)) head-effects))
      (s03-sampled-clock-record-agrees-p rom record next effects commit)))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-head-observer-reports-core-effects-followed-by-the-physical-score-effects
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                 (:instance acl2::s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                            (acl2::rom rom) (acl2::s reference) (acl2::pins pins) (acl2::edge edge) (acl2::field :tx))
                 (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                            (acl2::rom rom) (acl2::s reference) (acl2::pins pins) (acl2::edge edge)))
           :in-theory (union-theories '(s03-sampled-clock-record-agrees-p s03-trained-work-edge
                                        (:e acl2::tp-tx-pin) (:e member-equal) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
