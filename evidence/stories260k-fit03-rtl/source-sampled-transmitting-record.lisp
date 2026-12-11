(in-package "SV")
(include-book "source-sampled-quiet-idle-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-unrelated-reference-field-is-unchanged-by-the-transmit-update
  (equal (acl2::tp-get field (acl2::tp-set key value reference))
         (if (equal field key) value (acl2::tp-get field reference)))
  :hints (("Goal" :induct (put-assoc-equal key value reference)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(defthmd s03-a-transmitting-reference-clock-advances-only-the-uarts-and-emits-no-work
  (b* (((mv next effects commit) (acl2::ts-cycle pins edge rom reference))
       (tx (acl2::tp-get :tx reference)))
    (implies (and (equal (car pins) 1) tx)
      (and (equal (acl2::tp-get :tx next) (acl2::tp-tx-advance tx))
           (equal effects nil) (equal commit nil)
           (implies (not (member-equal field '(:rx :tx)))
             (equal (acl2::tp-get field next) (acl2::tp-get field reference))))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-cycle s03-an-unrelated-reference-field-is-unchanged-by-the-transmit-update
                                        mv-nth member-equal car-cons cdr-cons (:e equal) (:e eql)
                                        (:e zp) (:e binary-+)) (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-released-transmit-control-projects-reset-and-reply-strobes
  (and (equal (car (s03-transmit-command pre)) (s260-pin "rst_n" pre))
       (equal (cadr (s03-transmit-command pre)) (s260-pin "respond" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-transmit-command s03-measured-paths s260-pin car-cons cdr-cons
                                        (:e svar) (:e endp)) (theory 'minimal-theory))))))

(local (defthmd s03-a-quiet-released-word-continues-the-existing-reference-frame
  (implies (and (s03-quiet-transmit-command-p cmd) tx)
    (and (s03-reference-transmit-command-p cmd tx)
         (equal (s14-uart-reference-edge tx (s03-reference-transmit-word cmd))
                (acl2::tp-tx-advance tx))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-quiet-transmit-command-p s03-reference-transmit-command-p
                                        s03-reference-transmit-word s14-uart-reference-edge
                                        (:e logcar) (:e logbit) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-observer-encodes-the-exact-binary-transmit-value
  (equal (s260-pin-word (acl2::tp-tx-pin tx) 1 nil) (acl2::tp-tx-pin tx))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-tx-pin (:e s260-pin-word)) (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-parked-source-transmit-clock-matches-the-advancing-reference-frame-and-emits-no-work
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv next record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference-next effects commit) (acl2::ts-cycle pins edge rom reference))
       (tx (acl2::tp-get :tx reference))
       (cmd (s03-transmit-command pre))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor (s03-reference-transmit-word cmd))))
    (implies (and (equal (car pins) 1) tx
                  (s03-saved-transmit-state-matches-reference-p prior cursor tx)
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "respond" pre) 0)
                  (equal (s260-pin "clear" pre) 0) (equal (s260-pin "append_ok" pre) 0)
                  (equal (s260-pin "seed_write" pre) 0) (equal (s260-pin "done" pre) 0)
                  (equal (s260-pin "core_busy" pre) 0) (equal (s260-pin "sample_busy" pre) 0))
      (and (s03-sampled-clock-record-agrees-p rom record reference-next effects commit)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference-next)))))
  :hints (("Goal"
           :use ((:instance s03-released-transmit-control-projects-reset-and-reply-strobes
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 (:instance s03-a-released-physical-clock-with-respond-low-has-a-valid-quiet-transmit-command
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-a-quiet-released-word-continues-the-existing-reference-frame
                            (tx (acl2::tp-get :tx reference))
                            (cmd (s03-transmit-command (mv-nth 1 (s03-trained-work-edge prior pins)))))
                 (:instance s03-the-measured-released-reply-clock-refines-the-reference-transmitter
                            (common (s260-source-configuration)) (tx (acl2::tp-get :tx reference)))
                 s03-the-released-parked-clock-with-no-command-side-effects-emits-no-physical-events
                 s03-a-transmitting-reference-clock-advances-only-the-uarts-and-emits-no-work
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
           :in-theory (union-theories '(s03-trained-work-edge s03-the-observer-encodes-the-exact-binary-transmit-value
                                        s03-sampled-clock-record-agrees-p
                                        (:e acl2::tp-v2-effects-okp) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
