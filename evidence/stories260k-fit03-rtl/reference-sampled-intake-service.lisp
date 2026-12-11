(in-package "ACL2")
(include-book "reference-sampled-instruction-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-core-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-sampled-intake-core-clock-cannot-retire-the-instruction
  (implies (member-equal (tp-get :age s) '(0 1))
    (not (s03-reference-clock-retires-instruction-p rom s)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-clock-retires-instruction-p tp-slot
                                        member-equal nfix zp (:e equal) (:e zp)
                                        (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-setting-an-intake-field-preserves-the-request-owner
  (implies (not (equal key :owner))
    (equal (tp-get :owner (tp-set key value s)) (tp-get :owner s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-set tp-get)))))

(local (defthmd s03-a-sampled-intake-core-clock-keeps-the-request-owner
  (implies (member-equal (tp-get :age s) '(0 1))
    (equal (tp-get :owner (mv-nth 0 (ts-core-clock rom s))) (tp-get :owner s)))
  :hints (("Goal"
           :in-theory (union-theories '(ts-core-clock tp-slot member-equal nfix zp mv-nth
                                        s03-setting-an-intake-field-preserves-the-request-owner
                                        car-cons cdr-cons (:e equal) (:e zp) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-equal-intake-reference-fields-determine-the-same-decoded-transaction
  (implies (and (equal (tp-get :plan x) (tp-get :plan y))
                (equal (tp-get :index x) (tp-get :index y))
                (equal (tp-get :ram x) (tp-get :ram y))
                (equal (tp-get :tape x) (tp-get :tape y)))
    (equal (s03-sampled-decoded-transaction rom x) (s03-sampled-decoded-transaction rom y)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-decoded-instruction s03-sampled-decoded-transaction)
                                      (theory 'minimal-theory))))))

(make-event
  (let* ((service '(mv-nth 0 (ts-cycle pins edge rom s)))
       (core '(mv-nth 0 (ts-core-clock rom s)))
       (fields '(:plan :index :ram :tape :owner :age :txn))
       (instances
        (loop$ for field in fields collect
          `(:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (field ,field)))))
    `(defthmd s03-before-issue-the-released-reference-service-retains-the-decoded-transaction-and-owner
       (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (consp (tp-get :plan s))
                     (not (s03-sampled-reference-receives-clear-p s))
                     (member-equal (tp-get :age s) '(0 1))
                     (s03-sampled-latched-transaction-matches-p rom s))
         (and (equal (tp-get :plan ,service) (tp-get :plan s))
              (equal (tp-get :owner ,service) (tp-get :owner s))
              (equal (tp-get :age ,service) (1+ (nfix (tp-get :age s))))
              (equal (tp-get :txn ,service) (s03-sampled-decoded-transaction rom s))
              (equal (s03-sampled-decoded-transaction rom ,service) (s03-sampled-decoded-transaction rom s))))
       :hints (("Goal"
                :use (s03-a-sampled-intake-core-clock-cannot-retire-the-instruction
                      s03-a-sampled-intake-core-clock-keeps-the-request-owner
                      (:instance s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
                                 (engine s))
                      (:instance s03-equal-intake-reference-fields-determine-the-same-decoded-transaction
                                 (x ,service) (y ,core))
                      ,@instances)
                :in-theory (union-theories '((:e equal) (:e member-equal)) (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
