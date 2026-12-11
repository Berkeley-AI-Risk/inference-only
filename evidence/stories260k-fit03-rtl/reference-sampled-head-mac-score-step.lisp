(in-package "ACL2")
(include-book "reference-sampled-head-mac-clock-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-mac-events"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-ledger-maximum-of-a-reference-score-update-is-its-signed-prefix-maximum
  (equal (tp-get :maximum (ts-score row value s))
         (if (zp row) value (max value (ifix (tp-get :maximum s)))))
  :hints (("Goal"
           :use ((:instance s03-recording-a-completed-reference-logit-stores-one-score-and-updates-the-signed-maximum
                            (index row) (sampled s)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-a-live-reference-mac-has-a-work-plan-and-no-pending-reply
  (implies (s03-reference-logit-pin-state-p rom pos s)
    (and (consp (tp-get :plan s)) (not (tp-get :tx s))))
  :hints (("Goal" :in-theory (union-theories '(s03-reference-logit-pin-state-p (:e consp))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-a-retiring-tied-reference-mac-exposes-the-selected-row-and-result
  (let* ((index (tp-get :index s)) (row (floor index 64)) (col (mod index 64))
         (ram (tp-get :ram s)) (tape (tp-get :tape s))
         (tx (tp-get :txn s))
         (dot (tp-read (list :logit row) ram rom tape))
         (weight (tp-read (list :rom :emb 0 row col) ram rom tape))
         (activation (tp-read (list :n col) ram rom tape)))
    (implies (and (s03-reference-logit-pin-state-p rom pos s) (equal (tp-get :age s) 7)
                  (equal col 63) (s03-reference-retiring-logit-p s))
      (and (equal (cadr (nth 2 tx)) row)
           (equal (nth 3 tx) (+ dot (* weight activation))))))
  :hints (("Goal"
           :use (s03-the-actual-reference-tied-mac-record-orders-reads-issue-retirement-and-final-score
                 (:instance s03-the-reference-core-reports-and-stores-each-retiring-logit-in-its-own-row
                            (sampled s) (probe 0)))
           :in-theory (union-theories '(cons-equal car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (let* ((index '(tp-get :index s)) (age '(tp-get :age s))
         (row `(floor ,index 64)) (col `(mod ,index 64))
         (ram '(tp-get :ram s)) (tape '(tp-get :tape s))
         (dot `(tp-read (list :logit ,row) ,ram rom ,tape))
         (weight `(tp-read (list :rom :emb 0 ,row ,col) ,ram rom ,tape))
         (activation `(tp-read (list :n ,col) ,ram rom ,tape))
         (value `(+ ,dot (* ,weight ,activation)))
         (finished `(and (equal ,age 7) (equal ,col 63))))
    `(defthmd s03-the-actual-released-reference-mac-clock-stores-the-final-column-score-and-maximum
       (let* ((next (mv-nth 0 (ts-cycle pins edge rom s)))
              (core (mv-nth 0 (ts-core-clock rom s))))
         (implies (and (s03-reference-logit-pin-state-p rom pos s)
                       (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s)))
           (and (equal (tp-get :maximum next)
                       (if ,finished (tp-get :maximum (ts-score ,row ,value s)) (tp-get :maximum s)))
                (equal (tp-get :maximum next) (tp-get :maximum core))
                (equal (ts-row probe next)
                       (if (and ,finished (equal probe ,row)) (ifix ,value) (ts-row probe s))))))
       :hints (("Goal"
                :use (s03-an-actual-released-reference-mac-clock-advances-the-exact-age-and-slot
                      s03-a-live-reference-mac-has-a-work-plan-and-no-pending-reply
                      s03-a-retiring-tied-reference-mac-exposes-the-selected-row-and-result
                      (:instance s03-an-uncancelled-sampled-service-pin-reports-and-stores-the-retiring-logit (sampled s))
                      (:instance s03-released-sampled-service-pins-without-a-retiring-logit-retain-the-physical-sampler-model-fields
                                 (sampled s))
                      (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (field :maximum))
                      (:instance s03-the-ledger-maximum-of-a-reference-score-update-is-its-signed-prefix-maximum
                                 (row ,row) (value ,value)))
                :in-theory (union-theories '(ts-row car-cons cdr-cons (:e floor) (:e mod)
                                             (:e member-equal) (:e consp) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
