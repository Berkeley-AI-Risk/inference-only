(in-package "ACL2")
(include-book "reference-sampled-head-clear-and-logits"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-running-reference-logit-clear-is-a-busy-core-clock
  (implies (s03-reference-logit-clear-pin-state-p rom pos s)
    (and (consp (tp-get :plan s)) (not (tp-get :tx s))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-logit-clear-pin-state-p car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reference-clear-budget-is-zero-at-the-new-mac-entry
  (implies (s03-reference-head-mac-entry-p rom pos s)
    (equal (s03-reference-logit-clear-clocks-left pos s) 0))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-head-mac-entry-p s03-reference-logit-pin-state-p
                            s03-reference-logit-clear-clocks-left s03-reference-head-clear-block
                            s03-reference-head-logit-block tp-head tp-rms tp-block)
                           (tp-get s03-sampled-latched-transaction-matches-p))
           :do-not-induct t))))

(local (defthmd s03-a-released-reference-clear-pin-maintains-the-budget-and-the-core-request-fields
  (let ((next (mv-nth 0 (ts-cycle pins edge rom s))))
    (implies (and (s03-reference-logit-clear-pin-state-p rom pos s)
                  (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s))
                  (member-equal field '(:rng :seed :tape :owner)))
      (and (equal (tp-get field next) (tp-get field s))
           (or (s03-reference-logit-clear-pin-state-p rom pos next) (s03-reference-head-mac-entry-p rom pos next))
           (equal (s03-reference-logit-clear-clocks-left pos next)
                  (1- (s03-reference-logit-clear-clocks-left pos s))))))
  :hints (("Goal"
           :use (s03-a-running-reference-logit-clear-is-a-busy-core-clock
                 s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                 s03-a-released-logit-clear-pin-before-retirement-keeps-the-completed-clear-computation
                 s03-a-released-retiring-logit-clear-pin-keeps-the-clear-computation-and-starts-the-macs-at-the-boundary)
           :in-theory (union-theories '(s03-reference-head-mac-entry-p member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-released-reference-clear-pins-hold-the-tape-owner-seed-and-generator
  (implies (and (or (s03-reference-logit-clear-pin-state-p rom pos s)
                    (s03-reference-head-mac-entry-p rom pos s))
                (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
                (equal (len pins) (s03-reference-logit-clear-clocks-left pos s))
                (member-equal field '(:rng :seed :tape :owner)))
    (equal (tp-get field (s03-sampled-reference-after-pins pins edge rom s)) (tp-get field s)))
  :hints (("Goal"
           :induct (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
           :in-theory (union-theories '(s03-reference-service-prefix-is-released-and-uncancelled-p
                                        s03-sampled-reference-after-pins len endp
                                        (:type-prescription len) (:e consp) (:e equal) (:e binary-+) (:e <) fold-consts-in-+)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-the-reference-clear-budget-is-zero-at-the-new-mac-entry
                 (:instance s03-a-released-reference-clear-pin-maintains-the-budget-and-the-core-request-fields
                            (pins (car pins)))))))

(local (defun s03-reference-score-hold-frames-induction (pins edge rom s count)
  (if (endp pins)
      (list edge rom s count)
    (mv-let (next events commit) (ts-cycle (car pins) edge rom s)
      (declare (ignore events commit))
      (s03-reference-score-hold-frames-induction (cdr pins) (1+ edge) rom next
                        (if (s03-reference-retiring-logit-p s) (1+ count) count))))))

(defthmd s03-released-reference-mac-pins-hold-the-tape-owner-seed-and-generator
  (implies (and (s03-reference-logit-retirement-history-p pins edge rom s count scores)
                (member-equal field '(:rng :seed :tape :owner)))
    (equal (tp-get field (s03-sampled-reference-after-pins pins edge rom s)) (tp-get field s)))
  :hints (("Goal"
           :induct (s03-reference-score-hold-frames-induction pins edge rom s count)
           :in-theory (set-difference-theories
                        (union-theories '((:induction s03-reference-score-hold-frames-induction)
                                          s03-reference-logit-retirement-history-p
                                          s03-sampled-reference-after-pins
                                          endp member-equal (:e consp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :use ((:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (pins (car pins)))))))
