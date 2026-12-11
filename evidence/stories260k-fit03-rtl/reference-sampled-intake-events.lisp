(in-package "ACL2")
(include-book "reference-sampled-intake-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-reference-first-core-clock-sets-age-one
  (implies (equal (tp-get :age s) 0)
    (equal (tp-get :age (mv-nth 0 (ts-core-clock rom s))) 1))
  :hints (("Goal"
           :use ((:instance s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
                            (engine s)))
           :in-theory (union-theories '(s03-sampled-latched-transaction-matches-p
                                        s03-reference-clock-retires-instruction-p tp-slot
                                        nfix zp member-equal (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-reference-wait-effects-use-only-the-saved-transaction-and-owner
  (let ((tx (tp-get :txn s)))
    (implies (equal (tp-get :age s) 1)
      (equal (mv-nth 1 (ts-core-clock rom s))
             (if (member-eq (car tx) '(:embed :lut))
                 (tp-reads (last (cadr tx)) (tp-get :owner s))
               nil))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-core-clock tp-slot member-equal nfix zp mv-nth car-cons cdr-cons
                                        (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-first-service-transport-update-does-not-change-the-following-reference-wait-effects
  (let ((service-next (mv-nth 0 (ts-cycle pins edge rom s)))
        (core-next (mv-nth 0 (ts-core-clock rom s))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (consp (tp-get :plan s))
                  (not (s03-sampled-reference-receives-clear-p s)) (equal (tp-get :age s) 0))
      (equal (mv-nth 1 (ts-core-clock rom service-next))
             (mv-nth 1 (ts-core-clock rom core-next)))))
  :hints (("Goal"
           :use (s03-the-reference-first-core-clock-sets-age-one
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (field :age))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (field :owner))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (field :txn))
                 (:instance s03-reference-wait-effects-use-only-the-saved-transaction-and-owner
                            (s (mv-nth 0 (ts-cycle pins edge rom s))))
                 (:instance s03-reference-wait-effects-use-only-the-saved-transaction-and-owner
                            (s (mv-nth 0 (ts-core-clock rom s)))))
           :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
