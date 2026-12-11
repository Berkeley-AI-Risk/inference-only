(in-package "ACL2")
(include-book "reference-sampled-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthm s03-setting-a-sampled-instruction-field-retains-the-unselected-fields
  (equal (tp-get field (tp-set key value engine))
         (if (equal field key) value (tp-get field engine)))
  :hints (("Goal" :induct (put-assoc-equal key value engine)
           :in-theory (enable tp-set tp-get put-assoc-equal)))))

(local (defthmd s03-a-nonretiring-sampled-instruction-clock-only-advances-age-and-latches-the-transaction
  (let* ((age (nfix (tp-get :age engine)))
         (updated (if (zp age)
                      (tp-set :txn (s03-sampled-decoded-transaction rom engine) engine)
                    engine)))
    (implies (not (s03-reference-clock-retires-instruction-p rom engine))
      (equal (mv-nth 0 (ts-core-clock rom engine)) (tp-set :age (1+ age) updated))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-clock-retires-instruction-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        ts-core-clock mv-nth nth (:e zp) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
  (let ((next (mv-nth 0 (ts-core-clock rom engine))))
    (implies (and (s03-sampled-latched-transaction-matches-p rom engine)
                  (not (s03-reference-clock-retires-instruction-p rom engine)))
      (and (equal (tp-get :age next) (1+ (nfix (tp-get :age engine))))
           (equal (tp-get :plan next) (tp-get :plan engine))
           (equal (tp-get :index next) (tp-get :index engine))
           (equal (tp-get :ram next) (tp-get :ram engine))
           (equal (tp-get :tape next) (tp-get :tape engine))
           (equal (tp-get :txn next) (s03-sampled-decoded-transaction rom engine))
           (equal (s03-sampled-decoded-instruction next) (s03-sampled-decoded-instruction engine))
           (equal (s03-sampled-decoded-transaction rom next) (s03-sampled-decoded-transaction rom engine))
           (equal (s03-reference-clock-scratch-marks rom engine marks) marks))))
  :hints (("Goal"
           :use (s03-a-nonretiring-sampled-instruction-clock-only-advances-age-and-latches-the-transaction)
           :in-theory (set-difference-theories
                        (union-theories '(s03-setting-a-sampled-instruction-field-retains-the-unselected-fields
                                         s03-reference-clock-scratch-marks s03-sampled-latched-transaction-matches-p
                                         s03-sampled-decoded-instruction s03-sampled-decoded-transaction
                                         zp nfix natp (:e equal))
                                       (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t)))

(defthmd s03-the-reference-clock-reports-the-ordered-effects-of-the-latched-pre-head-transaction
  (let* ((age (nfix (tp-get :age engine)))
         (owner (tp-get :owner engine))
         (tx (s03-sampled-decoded-transaction rom engine))
         (op (car tx)) (args (cadr tx)) (dst (nth 2 tx)) (value (nth 3 tx))
         (indexed (member-eq op '(:embed :lut)))
         (retire (s03-reference-clock-retires-instruction-p rom engine)))
    (implies (and (s03-sampled-latched-transaction-matches-p rom engine)
                  (not (eq (car dst) :logit)))
      (equal (mv-nth 1 (ts-core-clock rom engine))
             (cond ((zp age) (tp-reads (if indexed (butlast args 1) args) owner))
                   ((and (equal age 1) indexed) (tp-reads (last args) owner))
                   ((equal age 2) (list (list :issue owner op args dst)))
                   (retire (list (list :write owner dst value)))
                   (t nil)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        s03-reference-clock-retires-instruction-p
                                        s03-sampled-latched-transaction-matches-p
                                        ts-core-clock mv-nth nth car-cons cdr-cons (:e equal)
                                        nfix zp (:e zp) (:e binary-+) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
