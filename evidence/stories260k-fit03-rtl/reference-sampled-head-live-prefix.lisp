(in-package "ACL2")
(include-book "reference-sampled-head-clear-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-score-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-reference-live-head-prefix-p (pins edge rom reference)
  (if (endp pins)
      t
    (mv-let (next effects commit) (ts-cycle (car pins) edge rom reference)
      (declare (ignore effects commit))
      (and (equal (caar pins) 1)
           (consp (tp-get :plan reference))
           (not (tp-get :tx reference))
           (not (s03-sampled-reference-receives-clear-p reference))
           (s03-reference-live-head-prefix-p (cdr pins) (1+ edge) rom next)))))

(local (defthmd s03-reference-logit-clear-keeps-its-plan-until-the-mac-boundary
  (let ((next (mv-nth 0 (ts-cycle pin edge rom s))))
    (implies (and (s03-reference-logit-clear-pin-state-p rom pos s)
                  (equal (car pin) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (consp (tp-get :plan s)) (not (tp-get :tx s))
           (or (s03-reference-logit-clear-pin-state-p rom pos next)
               (s03-reference-head-mac-entry-p rom pos next))
           (equal (s03-reference-logit-clear-clocks-left pos next)
                  (1- (s03-reference-logit-clear-clocks-left pos s))))))
  :hints (("Goal"
           :use ((:instance s03-a-released-logit-clear-pin-before-retirement-keeps-the-completed-clear-computation
                            (pins pin))
                 (:instance s03-a-released-retiring-logit-clear-pin-keeps-the-clear-computation-and-starts-the-macs-at-the-boundary
                            (pins pin)))
           :in-theory (union-theories '(s03-reference-head-mac-entry-p
                                        s03-reference-logit-clear-pin-state-p (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-reference-clear-budget-is-zero-after-entry-to-the-macs
  (implies (s03-reference-head-mac-entry-p rom pos s)
    (equal (s03-reference-logit-clear-clocks-left pos s) 0))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-head-mac-entry-p s03-reference-logit-pin-state-p
                            s03-reference-logit-clear-clocks-left s03-reference-head-clear-block
                            s03-reference-head-logit-block tp-head tp-rms tp-block)
                           (tp-get s03-sampled-latched-transaction-matches-p))
           :do-not-induct t))))

(defthmd s03-each-released-reference-pin-of-the-clear-prefix-has-an-active-head-plan-and-no-reply
  (implies (and (or (s03-reference-logit-clear-pin-state-p rom pos s)
                    (s03-reference-head-mac-entry-p rom pos s))
                (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
                (<= (len pins) (s03-reference-logit-clear-clocks-left pos s)))
    (s03-reference-live-head-prefix-p pins edge rom s))
  :hints (("Goal"
           :induct (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
           :in-theory (union-theories '(s03-reference-service-prefix-is-released-and-uncancelled-p
                                        s03-reference-live-head-prefix-p len endp
                                        (:type-prescription len) (:e consp) (:e equal)
                                        (:e binary-+) (:e <) fold-consts-in-+)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-the-reference-clear-budget-is-zero-after-entry-to-the-macs
                 (:instance s03-reference-logit-clear-keeps-its-plan-until-the-mac-boundary
                            (pin (car pins)))))))

(defthmd s03-each-released-reference-pin-in-the-score-retirement-history-has-an-active-head-plan-and-no-reply
  (implies (s03-reference-logit-retirement-history-p pins edge rom s count scores)
    (s03-reference-live-head-prefix-p pins edge rom s))
  :hints (("Goal"
           :induct (s03-reference-logit-retirement-history-p pins edge rom s count scores)
           :in-theory (union-theories '(s03-reference-logit-retirement-history-p
                                        s03-reference-live-head-prefix-p endp)
                                      (theory 'minimal-theory)))))
