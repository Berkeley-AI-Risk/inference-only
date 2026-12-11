(in-package "ACL2")
(include-book "reference-sampled-head-logit-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-active-transaction-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-retiring-reference-field-value
  (equal (tp-get field (tp-set key value sampled))
         (if (equal field key) value (tp-get field sampled)))
  :hints (("Goal" :induct (put-assoc-equal key value sampled)
           :in-theory (enable tp-get tp-set)))))

(local (defthmd s03-a-retiring-reference-core-clock-resets-age-and-advances-the-cursor
  (let* ((next (mv-nth 0 (ts-core-clock rom sampled)))
         (plan (tp-get :plan sampled))
         (index (nfix (tp-get :index sampled)))
         (ends (equal (1+ index) (tp-count (car plan)))))
    (implies (s03-reference-clock-retires-instruction-p rom sampled)
      (and (equal (tp-get :plan next) (if ends (cdr plan) plan))
           (equal (tp-get :index next) (if ends 0 (1+ index)))
           (equal (tp-get :age next) 0))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-core-clock ts-score ts-write-row ts-update
                                        s03-reference-clock-retires-instruction-p
                                        s03-retiring-reference-field-value
                                        mv-nth car-cons cdr-cons member-equal (:e equal) (:e endp)
                                        (:e zp) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (let* ((clock '(mv-nth 0 (ts-cycle pins edge rom s)))
         (fields '(:age :plan :index :ram))
         (transport (loop$ for field in fields collect
                      `(:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (field ,field)))))
    `(defthmd s03-a-released-reference-retirement-pin-writes-the-decoded-value-and-keeps-the-plan-schedule
       (let* ((plan (tp-get :plan s))
              (index (nfix (tp-get :index s)))
              (ends (equal (1+ index) (tp-count (car plan))))
              (decoded (s03-sampled-decoded-instruction s))
              (transaction (s03-sampled-decoded-transaction rom s)))
         (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (consp plan)
                       (not (s03-sampled-reference-receives-clear-p s))
                       (s03-sampled-latched-transaction-matches-p rom s)
                       (s03-reference-clock-retires-instruction-p rom s))
           (and (equal (tp-get :ram ,clock)
                       (tp-write (tp-address (cadar decoded) (cadr decoded)) (cadddr transaction) (tp-get :ram s)))
                (equal (tp-get :plan ,clock) (if ends (cdr plan) plan))
                (equal (tp-get :index ,clock) (if ends 0 (1+ index)))
                (equal (tp-get :age ,clock) 0))))
       :hints (("Goal"
                :use (,@transport
                      (:instance s03-a-retiring-reference-core-clock-resets-age-and-advances-the-cursor (sampled s))
                      (:instance stories260k-fit03-the-sampled-reference-ram-changes-only-at-the-decoded-retirement-with-the-current-transaction
                                 (engine s)))
                :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
