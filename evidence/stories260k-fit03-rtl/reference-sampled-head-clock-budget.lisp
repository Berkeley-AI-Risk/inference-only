(in-package "ACL2")
(include-book "reference-sampled-head-clear-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reference-head-clocks-left (pos s)
  (if (equal (tp-get :plan s) (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)))
      (+ 262144 (s03-reference-logit-clear-clocks-left pos s))
    (s03-reference-logit-clocks-left s)))

(defund s03-reference-head-clock-state-p (rom pos s)
  (or (s03-reference-logit-clear-pin-state-p rom pos s)
      (s03-reference-logit-pin-state-p rom pos s)
      (not (tp-get :plan s))))

(local (defthmd s03-the-combined-head-budget-reduces-to-the-current-reference-stage
  (and (implies (s03-reference-logit-clear-pin-state-p rom pos s)
         (equal (s03-reference-head-clocks-left pos s) (+ 262144 (s03-reference-logit-clear-clocks-left pos s))))
       (implies (s03-reference-logit-pin-state-p rom pos s)
         (equal (s03-reference-head-clocks-left pos s) (s03-reference-logit-clocks-left s)))
       (implies (not (tp-get :plan s))
         (and (equal (s03-reference-head-clocks-left pos s) 0) (equal (s03-reference-logit-clocks-left s) 0))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-head-clocks-left s03-reference-logit-clocks-left
                                        s03-reference-logit-clear-pin-state-p s03-reference-logit-pin-state-p
                                        cons-equal car-cons cdr-cons (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-first-reference-mac-clock-has-no-clear-clocks-and-the-full-mac-budget
  (implies (s03-reference-head-mac-entry-p rom pos s)
    (and (s03-reference-logit-pin-state-p rom pos s)
         (equal (s03-reference-logit-clear-clocks-left pos s) 0)
         (equal (s03-reference-head-clocks-left pos s) 262144)))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-head-mac-entry-p s03-reference-logit-pin-state-p
                            s03-reference-head-clocks-left s03-reference-logit-clear-clocks-left
                            s03-reference-logit-clocks-left s03-reference-head-clear-block
                            s03-reference-head-logit-block tp-head tp-rms tp-block)
                           (tp-get s03-sampled-latched-transaction-matches-p))
           :do-not-induct t))))

(defthmd s03-one-released-reference-head-clock-preserves-its-schedule-and-decrements-the-combined-budget
  (let ((next (mv-nth 0 (ts-cycle pins edge rom s))))
    (implies (and (s03-reference-head-clock-state-p rom pos s) (consp (tp-get :plan s))
                  (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (s03-reference-head-clock-state-p rom pos next)
           (equal (s03-reference-head-clocks-left pos next) (1- (s03-reference-head-clocks-left pos s))))))
  :hints (("Goal"
           :use (s03-the-combined-head-budget-reduces-to-the-current-reference-stage
                 (:instance s03-the-combined-head-budget-reduces-to-the-current-reference-stage
                            (s (mv-nth 0 (ts-cycle pins edge rom s))))
                 (:instance s03-the-first-reference-mac-clock-has-no-clear-clocks-and-the-full-mac-budget
                            (s (mv-nth 0 (ts-cycle pins edge rom s))))
                 s03-a-released-logit-clear-pin-before-retirement-keeps-the-completed-clear-computation
                 s03-a-released-retiring-logit-clear-pin-keeps-the-clear-computation-and-starts-the-macs-at-the-boundary
                 s03-a-released-reference-logit-pin-preserves-the-completed-arithmetic-before-retirement
                 s03-a-released-retiring-reference-logit-pin-preserves-the-completed-arithmetic-and-advances)
           :in-theory (union-theories '(s03-reference-head-clock-state-p s03-reference-head-mac-entry-p
                                        (:e consp) (:e equal) (:e binary-+) fold-consts-in-+
                                        associativity-of-+ commutativity-of-+)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
