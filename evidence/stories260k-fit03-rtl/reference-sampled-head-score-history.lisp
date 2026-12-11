(in-package "ACL2")
(include-book "reference-sampled-head-score-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-reference-logit-retirement-history-p (pins edge rom sampled count scores)
  (if (endp pins)
      (equal count 512)
    (let ((inputs (car pins)))
      (mv-let (next events commit) (ts-cycle inputs edge rom sampled)
        (declare (ignore events commit))
        (and (unsigned-byte-p 9 count)
           (equal (car inputs) 1) (not (tp-get :tx sampled)) (consp (tp-get :plan sampled))
           (not (s03-sampled-reference-receives-clear-p sampled))
           (if (s03-reference-retiring-logit-p sampled)
               (let* ((txn (tp-get :txn sampled)) (value (nth 3 txn)))
                 (and (equal (cadr (nth 2 txn)) count)
                      (equal value (nth count scores))
                      (signed-byte-p 40 value)
                      (s03-reference-logit-retirement-history-p (cdr pins) (1+ edge) rom next (1+ count) scores)))
             (s03-reference-logit-retirement-history-p (cdr pins) (1+ edge) rom next count scores)))))))

(local (defthmd s03-the-empty-reference-score-prefix-has-no-rows-to-check
  (s03-reference-head-score-prefix-p 0 scores sampled)
  :hints (("Goal"
           :expand ((s03-reference-head-score-prefix-p 0 scores sampled))
           :in-theory (union-theories '(natp) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-retiring-the-last-reference-row-initializes-the-sampling-loop
  (let ((next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (consp (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (s03-reference-retiring-logit-p sampled)
                  (equal (cadr (nth 2 (tp-get :txn sampled))) 511))
      (and (equal (tp-get :phase next) :read-score)
           (equal (tp-get :row next) 0)
           (equal (tp-get :total next) 0))))
  :hints (("Goal"
           :use ((:instance s03-an-uncancelled-sampled-service-pin-reports-and-stores-the-retiring-logit
                            (probe 511)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-reference-logit-retirement-prefix-yields-a-complete-bounded-bank-when-the-head-ends
  (let ((next (s03-sampled-reference-after-pins pins edge rom sampled)))
    (implies (and (s03-reference-logit-retirement-history-p pins edge rom sampled count scores)
                  (s03-reference-head-score-prefix-p count scores sampled)
                  (implies (posp count) (integerp (tp-get :maximum sampled)))
                  (implies (equal count 512)
                    (and (equal (tp-get :phase sampled) :read-score)
                         (equal (tp-get :row sampled) 0)
                         (equal (tp-get :total sampled) 0))))
      (and (s03-reference-head-score-prefix-p 512 scores next)
           (integerp (tp-get :maximum next))
           (equal (tp-get :phase next) :read-score)
           (equal (tp-get :row next) 0)
           (equal (tp-get :total next) 0))))
  :hints (("Goal"
           :induct (s03-reference-logit-retirement-history-p pins edge rom sampled count scores)
           :in-theory (union-theories '(s03-reference-logit-retirement-history-p s03-sampled-reference-after-pins
                                        unsigned-byte-p integer-range-p posp
                                        (:e equal) (:e consp) (:e endp) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/6"
           :use ((:instance s03-reference-service-pins-before-the-next-retirement-retain-the-checked-score-prefix
                            (pins (car pins)))))
          ("Subgoal *1/2"
           :use ((:instance s03-an-ordered-reference-logit-retirement-extends-the-correct-signed-prefix
                            (pins (car pins)))
                 (:instance s03-retiring-the-last-reference-row-initializes-the-sampling-loop
                            (pins (car pins))))))))

(defthmd stories260k-fit03-the-released-ordered-reference-head-pins-install-all-512-signed-scores-and-start-sampling
  (let ((next (s03-sampled-reference-after-pins pins edge rom sampled)))
    (implies (s03-reference-logit-retirement-history-p pins edge rom sampled 0 scores)
      (and (s03-reference-head-score-prefix-p 512 scores next)
           (integerp (tp-get :maximum next))
           (equal (tp-get :phase next) :read-score)
           (equal (tp-get :row next) 0)
           (equal (tp-get :total next) 0))))
  :hints (("Goal"
           :use (s03-the-empty-reference-score-prefix-has-no-rows-to-check
                 (:instance s03-reference-logit-retirement-prefix-yields-a-complete-bounded-bank-when-the-head-ends
                            (count 0)))
           :in-theory (union-theories '((:e equal) (:e posp)) (theory 'minimal-theory))
           :do-not-induct t)))
