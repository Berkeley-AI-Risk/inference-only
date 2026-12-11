(in-package "ACL2")
(include-book "reference-sampled-head-clear-pin-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reference-head-mac-entry-p (rom pos s)
  (and (s03-reference-logit-pin-state-p rom pos s)
       (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)))

(local (defthmd s03-a-ready-reference-clear-has-a-positive-clock-budget
  (implies (s03-reference-logit-clear-pin-state-p rom pos s)
    (< 0 (s03-reference-logit-clear-clocks-left pos s)))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-logit-clear-pin-state-p s03-reference-logit-clear-clocks-left
                            unsigned-byte-p integer-range-p nfix natp car-cons)
                           (tp-get))
           :do-not-induct t))))

(local (defthmd s03-the-mac-entry-clock-boundary-is-past-the-reference-clear-plan
  (implies (s03-reference-head-mac-entry-p rom pos s)
    (and (equal (s03-reference-logit-clear-clocks-left pos s) 0)
         (equal (s03-reference-logit-cleared-ram rom pos s) (tp-get :ram s))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-head-mac-entry-p s03-reference-logit-pin-state-p
                            s03-reference-logit-clear-clocks-left s03-reference-logit-cleared-ram
                            s03-reference-head-clear-block s03-reference-head-logit-block
                            tp-head tp-rms tp-block)
                           (tp-get tp-run-block s03-sampled-latched-transaction-matches-p))
           :do-not-induct t))))

(local (defthmd s03-a-released-logit-clear-pin-holds-the-correct-final-clear-memory-and-advances-the-boundary
  (let ((next (mv-nth 0 (ts-cycle pins edge rom s))))
    (implies (and (s03-reference-logit-clear-pin-state-p rom pos s)
                  (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (or (s03-reference-logit-clear-pin-state-p rom pos next) (s03-reference-head-mac-entry-p rom pos next))
           (equal (tp-get :tape next) (tp-get :tape s))
           (equal (s03-reference-logit-cleared-ram rom pos next) (s03-reference-logit-cleared-ram rom pos s))
           (equal (s03-reference-logit-clear-clocks-left pos next)
                  (1- (s03-reference-logit-clear-clocks-left pos s))))))
  :hints (("Goal"
           :use (s03-a-released-logit-clear-pin-before-retirement-keeps-the-completed-clear-computation
                 s03-a-released-retiring-logit-clear-pin-keeps-the-clear-computation-and-starts-the-macs-at-the-boundary)
           :in-theory (union-theories '(s03-reference-head-mac-entry-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-released-reference-clear-history-reaches-the-logit-macs-with-the-exact-cleared-ram
  (let ((next (s03-sampled-reference-after-pins pins edge rom s)))
    (implies (and (or (s03-reference-logit-clear-pin-state-p rom pos s)
                      (s03-reference-head-mac-entry-p rom pos s))
                  (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
                  (equal (len pins) (s03-reference-logit-clear-clocks-left pos s)))
      (and (s03-reference-head-mac-entry-p rom pos next)
           (equal (tp-get :tape next) (tp-get :tape s))
           (equal (tp-get :ram next) (s03-reference-logit-cleared-ram rom pos s)))))
  :hints (("Goal"
           :induct (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
           :in-theory (union-theories '(s03-reference-service-prefix-is-released-and-uncancelled-p
                                        s03-sampled-reference-after-pins len endp (:type-prescription len) (:e consp) (:e equal)
                                        (:e binary-+) (:e <) fold-consts-in-+)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-released-logit-clear-pin-holds-the-correct-final-clear-memory-and-advances-the-boundary
                            (pins (car pins)))
                 s03-the-mac-entry-clock-boundary-is-past-the-reference-clear-plan))
          ("Subgoal *1/1"
           :use (s03-a-ready-reference-clear-has-a-positive-clock-budget
                 s03-the-mac-entry-clock-boundary-is-past-the-reference-clear-plan))))

(defthmd s03-the-exact-4096-released-clear-pins-run-the-clear-block-before-the-reference-macs
  (let* ((next (s03-sampled-reference-after-pins pins edge rom s))
         (cleared (tp-run-block 512 (s03-reference-head-clear-block pos)
                                (tp-get :ram s) rom (tp-get :tape s))))
    (implies (and (s03-reference-logit-clear-pin-state-p rom pos s)
                  (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)
                  (equal (len pins) 4096)
                  (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s))
      (and (s03-reference-head-mac-entry-p rom pos next)
           (equal (tp-get :tape next) (tp-get :tape s))
           (equal (tp-get :ram next) cleared))))
  :hints (("Goal"
           :use (s03-the-released-reference-clear-history-reaches-the-logit-macs-with-the-exact-cleared-ram)
           :in-theory (union-theories '(s03-reference-logit-clear-pin-state-p
                                        s03-reference-logit-cleared-ram s03-reference-logit-clear-clocks-left
                                        car-cons (:e nfix) (:e binary-+) (:e binary-*) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
