(in-package "ACL2")
(include-book "reference-sampled-head-clock-budget"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-full-head-live-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthm s03-the-reference-head-clock-budget-is-an-integer
  (integerp (s03-reference-head-clocks-left pos s))
  :hints (("Goal" :in-theory (enable s03-reference-head-clocks-left s03-reference-logit-clear-clocks-left
                                     s03-reference-logit-clocks-left)))
  :rule-classes :type-prescription))

(defthmd s03-the-reference-head-clock-budget-is-positive-exactly-while-its-head-plan-is-active
  (implies (s03-reference-head-clock-state-p rom pos s)
    (if (consp (tp-get :plan s))
        (< 0 (s03-reference-head-clocks-left pos s))
      (and (not (tp-get :plan s)) (equal (s03-reference-head-clocks-left pos s) 0))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-head-clock-state-p s03-reference-logit-clear-pin-state-p
                            s03-reference-logit-pin-state-p s03-reference-head-clocks-left
                            s03-reference-logit-clear-clocks-left s03-reference-logit-clocks-left
                            unsigned-byte-p integer-range-p nfix natp)
                           (tp-get s03-sampled-latched-transaction-matches-p))
           :do-not-induct t)))

(defthmd s03-every-released-live-reference-head-prefix-advances-its-budget-by-the-number-of-actual-pins
  (let ((next (s03-sampled-reference-after-pins pins edge rom s)))
    (implies (and (s03-reference-head-clock-state-p rom pos s) (not (tp-get :tx s))
                  (s03-reference-live-head-prefix-p pins edge rom s))
      (and (s03-reference-head-clock-state-p rom pos next) (not (tp-get :tx next))
           (equal (s03-reference-head-clocks-left pos next)
                  (- (s03-reference-head-clocks-left pos s) (len pins))))))
  :hints (("Goal"
           :induct (s03-reference-live-head-prefix-p pins edge rom s)
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-live-head-prefix-p s03-sampled-reference-after-pins
                                          len endp atom (:e consp) (:e len) (:e equal) (:e binary-+) (:e unary--)
                                          (:type-prescription s03-the-reference-head-clock-budget-is-an-integer)
                                          associativity-of-+ fold-consts-in-+ unicity-of-0)
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :use ((:instance s03-one-released-reference-head-clock-preserves-its-schedule-and-decrements-the-combined-budget
                            (pins (car pins)))
                 (:instance s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                            (pins (car pins)))))))

(local (defthmd s03-at-the-reference-clear-entry-all-266240-head-clocks-remain
  (implies (and (s03-reference-logit-clear-pin-state-p rom pos s)
                (equal (tp-get :index s) 0) (equal (tp-get :age s) 0))
    (and (s03-reference-head-clock-state-p rom pos s)
         (not (tp-get :tx s)) (equal (s03-reference-head-clocks-left pos s) 266240)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-head-clock-state-p s03-reference-logit-clear-pin-state-p
                                        s03-reference-head-clocks-left s03-reference-logit-clear-clocks-left
                                        car-cons (:e nfix) (:e binary-+) (:e unary--) (:e binary-*) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-completed-released-reference-head-leaves-no-active-plan-and-no-reply
  (let ((next (s03-sampled-reference-after-pins (append clear macs) edge rom s)))
    (implies (and (natp edge) (equal (len clear) 4096) (equal (len macs) 262144)
                  (s03-reference-logit-clear-pin-state-p rom pos s)
                  (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)
                  (s03-reference-service-prefix-is-released-and-uncancelled-p (append clear macs) edge rom s))
      (and (not (tp-get :plan next)) (not (tp-get :tx next)))))
  :hints (("Goal"
           :use (s03-at-the-reference-clear-entry-all-266240-head-clocks-remain
                 s03-the-complete-released-reference-head-is-live-from-clear-entry-through-the-last-mac-clock
                 (:instance s03-every-released-live-reference-head-prefix-advances-its-budget-by-the-number-of-actual-pins
                            (pins (append clear macs)))
                 (:instance s03-the-reference-head-clock-budget-is-positive-exactly-while-its-head-plan-is-active
                            (s (s03-sampled-reference-after-pins (append clear macs) edge rom s))))
           :in-theory (union-theories '(len-of-append (:e binary-+) (:e unary--) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
