(in-package "ACL2")
(include-book "reference-pre-head-scratch-readiness"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-scratch-state-ready-p (engine-state marks)
  (s03-reference-scratch-plan-ready-p (tp-get :plan engine-state) (nfix (tp-get :index engine-state)) marks))

(defund s03-reference-clock-retires-instruction-p (rom engine-state)
  (let* ((age (nfix (tp-get :age engine-state)))
         (current (tp-decode (car (tp-get :plan engine-state)) (nfix (tp-get :index engine-state))))
         (txn (if (zp age) (tp-transaction current (tp-get :ram engine-state) rom (tp-get :tape engine-state))
                (tp-get :txn engine-state))))
    (equal age (1- (tp-slot (car txn))))))

(defund s03-reference-clock-scratch-marks (rom engine-state marks)
  (if (s03-reference-clock-retires-instruction-p rom engine-state)
      (s14-marks-after-instruction (tp-decode (car (tp-get :plan engine-state)) (nfix (tp-get :index engine-state))) marks)
    marks))

(local (defthmd s03-setting-a-reference-state-field-preserves-every-other-field
  (equal (tp-get field (tp-set key value engine-state))
         (if (equal field key) value (tp-get field engine-state)))
  :hints (("Goal"
           :induct (put-assoc-equal key value engine-state)
           :in-theory (enable tp-set tp-get put-assoc-equal)))))

(local (defthmd s03-an-original-engine-clock-only-advances-the-instruction-cursor-on-retirement
  (let* ((next (mv-nth 0 (tp-engine rom engine-state)))
         (plan (tp-get :plan engine-state))
         (index (nfix (tp-get :index engine-state)))
         (retire (s03-reference-clock-retires-instruction-p rom engine-state))
         (end-block (equal (+ 1 index) (tp-count (car plan)))))
    (and (equal (tp-get :plan next) (if (and retire end-block) (cdr plan) plan))
         (equal (nfix (tp-get :index next))
                (if retire (if end-block 0 (+ 1 index)) index))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-clock-retires-instruction-p tp-engine tp-reply
                                        s03-setting-a-reference-state-field-preserves-every-other-field nfix mv-nth
                                        (:e mv-nth) (:e equal) (:e zp) (:e nth) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-common-reference-engine-clock-preserves-scratch-readiness-with-exact-retirement-marks
  (implies (and (consp (tp-get :plan engine-state)) (s03-scratch-state-ready-p engine-state marks))
    (s03-scratch-state-ready-p (mv-nth 0 (tp-engine rom engine-state))
      (s03-reference-clock-scratch-marks rom engine-state marks)))
  :hints (("Goal"
           :use (s03-an-original-engine-clock-only-advances-the-instruction-cursor-on-retirement
                 (:instance stories260k-fit03-marking-the-reference-store-preserves-scratch-readiness-at-either-cursor-successor
                            (plan (tp-get :plan engine-state)) (index (nfix (tp-get :index engine-state)))))
           :in-theory (union-theories '(s03-scratch-state-ready-p s03-reference-clock-scratch-marks)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-a-ready-common-reference-engine-has-a-defined-scratch-read-for-each-decoded-operand
  (let ((decoded (tp-decode (car (tp-get :plan engine-state)) (nfix (tp-get :index engine-state)))))
    (implies (and (consp (tp-get :plan engine-state)) (s03-scratch-state-ready-p engine-state marks))
      (s14-ready-scratch-args (cddar decoded) (cadr decoded) marks)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-ready-running-reference-suffix-has-defined-sources-for-the-decoded-instruction
                            (plan (tp-get :plan engine-state)) (index (nfix (tp-get :index engine-state)))))
           :in-theory (union-theories '(s03-scratch-state-ready-p) (theory 'minimal-theory))))
  :rule-classes nil)
