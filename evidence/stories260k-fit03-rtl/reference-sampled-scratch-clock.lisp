(in-package "ACL2")
(include-book "reference-pre-head-scratch-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-sampled-decoded-instruction (engine)
  (tp-decode (car (tp-get :plan engine)) (nfix (tp-get :index engine))))

(defund s03-sampled-decoded-transaction (rom engine)
  (tp-transaction (s03-sampled-decoded-instruction engine)
                  (tp-get :ram engine) rom (tp-get :tape engine)))

(defund s03-sampled-latched-transaction-matches-p (rom engine)
  (or (zp (tp-get :age engine))
      (equal (tp-get :txn engine) (s03-sampled-decoded-transaction rom engine))))

(local (defthmd s03-setting-a-sampled-engine-field-preserves-the-other-values
  (equal (tp-get field (tp-set key value engine))
         (if (equal field key) value (tp-get field engine)))
  :hints (("Goal" :induct (put-assoc-equal key value engine)
           :in-theory (enable tp-set tp-get put-assoc-equal)))))

(local (defthmd s03-the-sampled-reference-score-update-only-sets-score-fields
  (implies (not (member-equal field '(:maximum :rows :phase :row :total)))
    (equal (tp-get field (ts-score index value engine)) (tp-get field engine)))
  :hints (("Goal"
           :in-theory (union-theories '(ts-score ts-write-row ts-update endp
                                        s03-setting-a-sampled-engine-field-preserves-the-other-values
                                        car-cons cdr-cons member-equal (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-sampled-reference-engine-latches-the-current-transaction-until-retirement
  (implies (s03-sampled-latched-transaction-matches-p rom engine)
    (s03-sampled-latched-transaction-matches-p rom (mv-nth 0 (ts-core-clock rom engine))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-latched-transaction-matches-p s03-sampled-decoded-transaction
                                        s03-sampled-decoded-instruction ts-core-clock ts-update endp nfix mv-nth
                                        s03-setting-a-sampled-engine-field-preserves-the-other-values
                                        s03-the-sampled-reference-score-update-only-sets-score-fields
                                        tp-slot (:e mv-nth) (:e equal) (:e zp) (:e nth) (:e member-equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-the-sampled-reference-ram-changes-only-at-the-decoded-retirement-with-the-current-transaction
  (let* ((next (mv-nth 0 (ts-core-clock rom engine)))
         (decoded (s03-sampled-decoded-instruction engine))
         (transaction (s03-sampled-decoded-transaction rom engine))
         (ram (tp-get :ram engine))
         (retire (equal (nfix (tp-get :age engine)) (1- (tp-slot (car transaction))))))
    (implies (s03-sampled-latched-transaction-matches-p rom engine)
      (and (equal (s03-reference-clock-retires-instruction-p rom engine) retire)
           (equal (tp-get :ram next)
                  (if retire (tp-write (tp-address (cadar decoded) (cadr decoded)) (cadddr transaction) ram) ram)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-latched-transaction-matches-p s03-sampled-decoded-transaction
                                        s03-sampled-decoded-instruction s03-reference-clock-retires-instruction-p
                                        ts-core-clock ts-update endp nfix mv-nth tp-transaction
                                        s03-setting-a-sampled-engine-field-preserves-the-other-values
                                        s03-the-sampled-reference-score-update-only-sets-score-fields
                                        nth car-cons cdr-cons (:e equal) (:e zp) (:e binary-+) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-the-sampled-reference-cursor-advances-only-on-retirement
  (let* ((next (mv-nth 0 (ts-core-clock rom engine)))
         (plan (tp-get :plan engine))
         (index (nfix (tp-get :index engine)))
         (retire (s03-reference-clock-retires-instruction-p rom engine))
         (end-block (equal (+ 1 index) (tp-count (car plan)))))
    (and (equal (tp-get :plan next) (if (and retire end-block) (cdr plan) plan))
         (equal (nfix (tp-get :index next))
                (if retire (if end-block 0 (+ 1 index)) index))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-clock-retires-instruction-p ts-core-clock ts-update
                                        s03-setting-a-sampled-engine-field-preserves-the-other-values endp nfix mv-nth
                                        s03-the-sampled-reference-score-update-only-sets-score-fields
                                        (:e equal) (:e zp) (:e nth) (:e member-equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-sampled-reference-clock-preserves-definedness-through-the-actual-sampled-plan
  (implies (and (consp (tp-get :plan engine)) (s03-scratch-state-ready-p engine marks))
    (s03-scratch-state-ready-p (mv-nth 0 (ts-core-clock rom engine))
      (s03-reference-clock-scratch-marks rom engine marks)))
  :hints (("Goal"
           :use (s03-the-sampled-reference-cursor-advances-only-on-retirement
                 (:instance stories260k-fit03-marking-the-reference-store-preserves-scratch-readiness-at-either-cursor-successor
                            (plan (tp-get :plan engine)) (index (nfix (tp-get :index engine)))))
           :in-theory (union-theories '(s03-scratch-state-ready-p s03-reference-clock-scratch-marks)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
