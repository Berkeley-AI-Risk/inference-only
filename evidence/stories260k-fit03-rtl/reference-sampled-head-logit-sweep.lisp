(in-package "ACL2")
(include-book "reference-sampled-head-logit-pin-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-retiring-score-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-logit-row-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-score-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun-sk s03-reference-logit-vector-fits-signed-words-p (scores)
  (forall row
    (implies (unsigned-byte-p 9 row)
      (signed-byte-p 40 (nth row scores))))
  :rewrite :direct)

(defund s03-reference-logit-sweep-cursor-p (rom pos s count scores)
  (and (equal count (if (consp (tp-get :plan s)) (floor (tp-get :index s) 64) 512))
       (implies (consp (tp-get :plan s))
         (and (s03-reference-logit-pin-state-p rom pos s)
              (equal scores (ts-read-logits 512 (s03-reference-logit-completed-ram rom pos s)
                                            rom (tp-get :tape s)))))))

(local (defthmd s03-ready-logit-clocks-have-a-nine-bit-score-row-and-positive-time-to-run
  (implies (s03-reference-logit-pin-state-p rom pos s)
    (and (consp (tp-get :plan s))
         (unsigned-byte-p 9 (floor (tp-get :index s) 64))
         (posp (s03-reference-logit-clocks-left s))))
  :hints (("Goal"
           :use ((:instance s03-a-valid-head-instruction-index-identifies-a-nine-bit-logit-row
                            (index (tp-get :index s))))
           :in-theory (e/d (s03-reference-logit-pin-state-p s03-reference-logit-clocks-left
                            unsigned-byte-p integer-range-p nfix natp posp)
                           (tp-get floor))
           :do-not-induct t))))

(local (defthmd s03-a-released-logit-pin-saves-the-next-sweep-cursor-and-its-final-score-value
  (let* ((next (mv-nth 0 (ts-cycle pins edge rom s)))
         (score (s03-reference-retiring-logit-p s))
         (txn (tp-get :txn s)))
    (implies (and (consp (tp-get :plan s))
                  (s03-reference-logit-sweep-cursor-p rom pos s count scores)
                  (s03-reference-logit-vector-fits-signed-words-p scores)
                  (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (unsigned-byte-p 9 count)
           (not (tp-get :tx s))
           (equal (s03-reference-logit-clocks-left next) (1- (s03-reference-logit-clocks-left s)))
           (s03-reference-logit-sweep-cursor-p rom pos next (if score (1+ count) count) scores)
           (implies score
             (and (equal (cadr (nth 2 txn)) count)
                  (equal (nth 3 txn) (nth count scores))
                  (signed-byte-p 40 (nth 3 txn)))))))
  :hints (("Goal"
           :use (s03-ready-logit-clocks-have-a-nine-bit-score-row-and-positive-time-to-run
                 s03-a-released-reference-logit-pin-preserves-the-completed-arithmetic-before-retirement
                 s03-a-released-retiring-reference-logit-pin-preserves-the-completed-arithmetic-and-advances
                 s03-the-value-of-the-last-latched-mac-is-exactly-the-completed-reference-score-at-its-row
                 (:instance s03-the-reference-logit-publishes-a-score-on-the-last-mac-clock-of-each-row (sampled s))
                 (:instance s03-the-next-head-instruction-is-in-the-same-row-unless-the-current-column-is-last
                            (index (tp-get :index s)))
                 (:instance s03-ready-logit-clocks-have-a-nine-bit-score-row-and-positive-time-to-run
                            (s (mv-nth 0 (ts-cycle pins edge rom s))))
                 (:instance s03-reference-logit-vector-fits-signed-words-p-necc (row (floor (tp-get :index s) 64))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-logit-sweep-cursor-p s03-reference-logit-pin-state-p
                                          s03-reference-logit-completed-ram unsigned-byte-p integer-range-p nfix natp zp car-cons cdr-cons cons-equal
                                          (:e equal) (:e expt) (:e <) (:e mod) (:e floor) (:e binary-+) (:e unary--)
                                          associativity-of-+ commutativity-of-+ fold-consts-in-+)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthm s03-the-length-of-a-pin-history-is-zero-exactly-when-it-is-empty
  (equal (equal (len pins) 0) (not (consp pins)))
  :hints (("Goal" :expand ((len pins))))))

(local (defthm s03-the-sweep-budget-has-more-pins-exactly-while-the-head-plan-is-running
  (implies (and (s03-reference-logit-sweep-cursor-p rom pos s count scores)
                (equal (len pins) (s03-reference-logit-clocks-left s)))
    (and (iff (consp pins) (consp (tp-get :plan s)))
         (implies (not (consp pins)) (equal count 512))))
  :hints (("Goal"
           :use (s03-ready-logit-clocks-have-a-nine-bit-score-row-and-positive-time-to-run)
           :in-theory (e/d (s03-reference-logit-sweep-cursor-p s03-reference-logit-clocks-left)
                           (tp-get s03-reference-logit-pin-state-p ts-read-logits floor))
           :do-not-induct t))
  :rule-classes nil))

(local (defun s03-reference-logit-sweep-induction (pins edge rom s count)
  (if (endp pins)
      (list edge rom s count)
    (mv-let (next events commit) (ts-cycle (car pins) edge rom s)
      (declare (ignore events commit))
      (s03-reference-logit-sweep-induction
        (cdr pins) (1+ edge) rom next
        (if (s03-reference-retiring-logit-p s) (1+ count) count))))))

(defthmd s03-all-released-reference-logit-pins-retire-the-final-reference-scores-in-order
  (implies (and (s03-reference-logit-sweep-cursor-p rom pos s count scores)
                (s03-reference-logit-vector-fits-signed-words-p scores)
                (equal (len pins) (s03-reference-logit-clocks-left s))
                (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s))
    (s03-reference-logit-retirement-history-p pins edge rom s count scores))
  :hints (("Goal"
           :induct (s03-reference-logit-sweep-induction pins edge rom s count)
           :in-theory (set-difference-theories
                        (union-theories '((:induction s03-reference-logit-sweep-induction)
                                          s03-reference-logit-retirement-history-p
                                          s03-reference-service-prefix-is-released-and-uncancelled-p
                                          len endp (:type-prescription len)
                                          (:e consp) (:e equal) (:e binary-+) (:e <)
                                          fold-consts-in-+)
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :use (s03-the-sweep-budget-has-more-pins-exactly-while-the-head-plan-is-running
                 (:instance s03-a-released-logit-pin-saves-the-next-sweep-cursor-and-its-final-score-value
                            (pins (car pins)))))
          ("Subgoal *1/1"
           :use (s03-the-sweep-budget-has-more-pins-exactly-while-the-head-plan-is-running))))

(defthmd s03-the-exact-262144-released-reference-logit-clocks-install-the-completed-model-scores
  (let ((scores (ts-read-logits 512 (s03-reference-logit-completed-ram rom pos s) rom (tp-get :tape s))))
    (implies (and (s03-reference-logit-pin-state-p rom pos s)
                  (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)
                  (equal (len pins) 262144)
                  (s03-reference-logit-vector-fits-signed-words-p scores)
                  (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s))
      (s03-reference-logit-retirement-history-p pins edge rom s 0 scores)))
  :hints (("Goal"
           :use ((:instance s03-all-released-reference-logit-pins-retire-the-final-reference-scores-in-order
                            (count 0)
                            (scores (ts-read-logits 512 (s03-reference-logit-completed-ram rom pos s) rom (tp-get :tape s)))))
           :in-theory (union-theories '(s03-reference-logit-pin-state-p s03-reference-logit-clocks-left
                                        s03-reference-logit-sweep-cursor-p car-cons cdr-cons
                                        (:e floor) (:e nfix) (:e binary-+) (:e binary-*) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
