(in-package "ACL2")
(include-book "reference-sampled-instruction-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-core-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-replacing-another-reference-field-keeps-the-selected-field
  (implies (not (equal key field))
    (equal (tp-get field (tp-set key value state)) (tp-get field state)))
  :hints (("Goal" :induct (put-assoc-equal key value state)
           :in-theory (enable tp-get tp-set)))))

(local (defthmd s03-a-reference-core-step-keeps-the-request-owner-tape-seed-and-rng
  (implies (member-equal field '(:owner :tape :seed :rng))
    (equal (tp-get field (mv-nth 0 (ts-core-clock rom s))) (tp-get field s)))
  :hints (("Goal"
           :in-theory (union-theories '(ts-core-clock ts-score ts-write-row ts-update
                                        s03-replacing-another-reference-field-keeps-the-selected-field
                                        mv-nth member-equal car-cons cdr-cons (:e endp) (:e equal)
                                        (:e zp) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
  (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (consp (tp-get :plan s))
                (not (s03-sampled-reference-receives-clear-p s))
                (member-equal field '(:owner :tape :seed :rng)))
    (equal (tp-get field (mv-nth 0 (ts-cycle pins edge rom s))) (tp-get field s)))
  :hints (("Goal"
           :use (s03-a-reference-core-step-keeps-the-request-owner-tape-seed-and-rng
                 s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock)
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-decoded-transaction-depends-only-on-reference-plan-position-and-memory
  (implies (and (equal (tp-get :plan left) (tp-get :plan right))
                (equal (tp-get :index left) (tp-get :index right))
                (equal (tp-get :ram left) (tp-get :ram right))
                (equal (tp-get :tape left) (tp-get :tape right)))
    (equal (s03-sampled-decoded-transaction rom left)
           (s03-sampled-decoded-transaction rom right)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-decoded-transaction s03-sampled-decoded-instruction)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (let* ((service '(mv-nth 0 (ts-cycle pins edge rom s)))
       (fields '(:age :plan :index :ram :tape :txn))
       (inst (loop$ for field in fields collect
         `(:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (field ,field)))))
    `(defthmd s03-an-uncancelled-service-clock-before-retirement-keeps-the-active-transaction
       (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (consp (tp-get :plan s))
                     (not (s03-sampled-reference-receives-clear-p s))
                     (s03-sampled-latched-transaction-matches-p rom s)
                     (not (s03-reference-clock-retires-instruction-p rom s)))
         (and (equal (tp-get :age ,service) (1+ (nfix (tp-get :age s))))
              (equal (tp-get :plan ,service) (tp-get :plan s))
              (equal (tp-get :index ,service) (tp-get :index s))
              (equal (tp-get :ram ,service) (tp-get :ram s))
              (equal (tp-get :tape ,service) (tp-get :tape s))
              (equal (tp-get :txn ,service) (s03-sampled-decoded-transaction rom s))
              (equal (s03-sampled-decoded-transaction rom ,service) (s03-sampled-decoded-transaction rom s))
              (equal (s03-reference-clock-scratch-marks rom s marks) marks)))
       :hints (("Goal"
                :use (,@inst
                      (:instance s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
                                 (engine s))
                      (:instance s03-the-decoded-transaction-depends-only-on-reference-plan-position-and-memory
                                 (left ,service) (right s)))
                :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
