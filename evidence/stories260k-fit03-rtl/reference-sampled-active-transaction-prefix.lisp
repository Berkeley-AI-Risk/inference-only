(in-package "ACL2")
(include-book "reference-sampled-working-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-reference-service-prefix-is-released-and-uncancelled-p (pins edge rom s)
  (if (endp pins) t
    (mv-let (next events commit) (ts-cycle (car pins) edge rom s)
      (declare (ignore events commit))
      (and (equal (caar pins) 1)
           (not (s03-sampled-reference-receives-clear-p s))
           (s03-reference-service-prefix-is-released-and-uncancelled-p
             (cdr pins) (1+ edge) rom next)))))

(local (defthmd s03-a-reference-clock-with-age-below-the-slot-end-cannot-retire
  (implies (and (s03-sampled-latched-transaction-matches-p rom s)
                (natp (tp-get :age s))
                (< (tp-get :age s) (1- (tp-slot (car (s03-sampled-decoded-transaction rom s))))))
    (not (s03-reference-clock-retires-instruction-p rom s)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-clock-retires-instruction-p
                                        s03-sampled-latched-transaction-matches-p s03-sampled-decoded-transaction
                                        s03-sampled-decoded-instruction nfix zp natp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-target-age-budget-keeps-a-nonempty-prefix-before-retirement
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) last-age))
    (and (< age last-age) (natp (1+ age))
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(defthmd s03-a-released-reference-prefix-keeps-its-active-transaction-until-the-retirement-clock
  (let* ((age (tp-get :age s))
       (transaction (s03-sampled-decoded-transaction rom s))
       (last-age (1- (tp-slot (car transaction))))
       (next (s03-sampled-reference-after-pins pins edge rom s)))
    (implies (and (natp age) (consp (tp-get :plan s)) (not (tp-get :tx s))
                  (s03-sampled-latched-transaction-matches-p rom s)
                  (<= (+ age (len pins)) last-age)
                  (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s))
      (and (equal (tp-get :age next) (+ age (len pins)))
           (equal (tp-get :plan next) (tp-get :plan s))
           (equal (tp-get :index next) (tp-get :index s))
           (equal (tp-get :owner next) (tp-get :owner s))
           (equal (tp-get :ram next) (tp-get :ram s))
           (equal (tp-get :tape next) (tp-get :tape s))
           (equal (tp-get :seed next) (tp-get :seed s))
           (equal (tp-get :rng next) (tp-get :rng s))
           (equal (s03-sampled-decoded-transaction rom next) transaction)
           (s03-sampled-latched-transaction-matches-p rom next)
           (not (tp-get :tx next)))))
  :hints (("Goal"
           :induct (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
           :in-theory (e/d (s03-sampled-reference-after-pins s03-reference-service-prefix-is-released-and-uncancelled-p
                            s03-sampled-latched-transaction-matches-p len nfix)
                           (ts-cycle tp-slot tp-get s03-sampled-decoded-transaction)))
          ("Subgoal *1/2"
           :use ((:instance s03-the-target-age-budget-keeps-a-nonempty-prefix-before-retirement
                            (age (tp-get :age s)) (last-age (1- (tp-slot (car (s03-sampled-decoded-transaction rom s))))))
                 s03-a-reference-clock-with-age-below-the-slot-end-cannot-retire
                 (:instance s03-an-uncancelled-service-clock-before-retirement-keeps-the-active-transaction
                            (pins (car pins)))
                 (:instance s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                            (pins (car pins)))
                 (:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (pins (car pins)) (field :owner))
                 (:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (pins (car pins)) (field :seed))
                 (:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (pins (car pins)) (field :rng))))))
