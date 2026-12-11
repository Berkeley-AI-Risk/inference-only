(in-package "SV")
(include-book "source-sampled-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-observed-reset-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-reference-reset-cycle-is-independent-of-the-prior-state
  (implies (equal (car pins) 0)
    (equal (acl2::ts-cycle pins edge rom reference) (mv (acl2::ts-reset) '((:reset)) nil)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-cycle (:e eql)) (theory 'minimal-theory))))))

(local (defthmd s03-an-idle-uart-and-single-reset-event-agree-with-the-reference-reset-state
  (s03-sampled-clock-record-agrees-p rom '(((:uart-tx . 1)) ((:reset))) (acl2::ts-reset) '((:reset)) nil)
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-clock-record-agrees-p (:e acl2::ts-reset)
                                        (:e acl2::tp-get) (:e acl2::tp-tx-pin) (:e acl2::tp-v2-effects-okp)
                                        (:e true-listp) (:e len) (:e not) (:e equal) (:e cons))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-source-reset-record-matches-the-public-reference-cycle
  (b* (((mv & record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference-next reference-events reference-commit) (acl2::ts-cycle pins edge rom reference)))
    (implies (equal (car pins) 0)
      (and (s03-sampled-clock-record-agrees-p rom record reference-next reference-events reference-commit)
           (equal ghost-next nil)
           (equal reference-next (acl2::ts-reset)))))
  :hints (("Goal"
           :use (stories260k-fit03-a-source-reset-clock-emits-only-reset-and-an-idle-tx-and-clears-ownership
                 s03-the-reference-reset-cycle-is-independent-of-the-prior-state
                 s03-an-idle-uart-and-single-reset-event-agree-with-the-reference-reset-state)
           :in-theory (union-theories '(mv-nth car-cons cdr-cons (:e zp) (:e binary-+)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)

(defthmd s03-the-first-source-reset-starts-history-matching-from-the-reset-reference
  (b* ((pin (list 0 rx))
       (history (cons pin tail))
       (next (mv-nth 0 (s03-observe-sampled-source-edge powerup pin 0 nil))))
    (equal (acl2::ts-matches history (s03-observed-sampled-source-trace history powerup 0 nil)
                             0 rom reference)
           (acl2::ts-matches tail (s03-observed-sampled-source-trace tail next 1 nil)
                             1 rom (acl2::ts-reset))))
  :hints (("Goal"
           :use ((:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                            (history (cons (list 0 rx) tail)) (prior powerup) (edge 0) (ghost nil))
                 (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                            (history tail) (prior (mv-nth 0
                                                  (s03-observe-sampled-source-edge powerup (list 0 rx) 0 nil)))
                            (edge 1) (ghost nil) (reference (acl2::ts-reset)))
                 (:instance stories260k-fit03-the-source-reset-record-matches-the-public-reference-cycle
                            (prior powerup) (pins (list 0 rx)) (edge 0) (ghost nil)))
           :expand ((s03-source-and-reference-clocks-agree-p
                     (cons (list 0 rx) tail) powerup 0 nil rom reference))
           :in-theory (union-theories '(s03-the-reference-reset-cycle-is-independent-of-the-prior-state
                                        mv-nth car-cons cdr-cons (:e endp) (:e natp) (:e equal)
                                        (:e binary-+) (:e nfix) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
