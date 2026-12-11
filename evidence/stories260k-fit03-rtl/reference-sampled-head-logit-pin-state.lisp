(in-package "ACL2")
(include-book "reference-sampled-head-logit-arithmetic"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-retirement-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reference-logit-pin-state-p (rom pos s)
  (and (equal (tp-get :plan s) (list (s03-reference-head-logit-block pos)))
       (not (tp-get :tx s))
       (unsigned-byte-p 15 (tp-get :index s))
       (unsigned-byte-p 3 (tp-get :age s))
       (s03-sampled-latched-transaction-matches-p rom s)))

(defund s03-reference-logit-clocks-left (s)
  (if (consp (tp-get :plan s))
      (- (* 8 (- 32768 (nfix (tp-get :index s)))) (nfix (tp-get :age s)))
    0))

(defund s03-reference-logit-completed-ram (rom pos s)
  (if (consp (tp-get :plan s))
      (tp-run-block (- 32768 (nfix (tp-get :index s)))
                    (s03-reference-head-logit-block pos) (tp-get :ram s) rom (tp-get :tape s))
    (tp-get :ram s)))

(local (defthmd s03-a-logit-pin-retires-exactly-when-its-age-is-seven
  (implies (s03-reference-logit-pin-state-p rom pos s)
    (equal (s03-reference-clock-retires-instruction-p rom s)
           (equal (tp-get :age s) 7)))
  :hints (("Goal"
           :use ((:instance s03-the-latched-head-logit-transaction-addresses-exactly-its-scheduled-output-row
                            (sampled s)))
           :in-theory (union-theories '(s03-reference-logit-pin-state-p s03-reference-clock-retires-instruction-p
                                        s03-sampled-latched-transaction-matches-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        unsigned-byte-p integer-range-p nfix zp natp car-cons
                                        (:e tp-slot) (:e expt) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-reference-logit-destination-equals-the-transaction-destination
  (equal (nth 2 (s03-sampled-decoded-transaction rom s))
         (tp-address (cadar (s03-sampled-decoded-instruction s))
                     (cadr (s03-sampled-decoded-instruction s))))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-decoded-transaction tp-transaction)
                           (tp-address tp-read tp-args tp-value s03-sampled-decoded-instruction))
           :do-not-induct t))))

(local (defthmd s03-the-reference-logit-transaction-value-is-the-fourth-field
  (equal (nth 3 transaction) (cadddr transaction))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd s03-a-released-reference-logit-pin-preserves-the-completed-arithmetic-before-retirement
  (let ((next (mv-nth 0 (ts-cycle pins edge rom s))))
    (implies (and (s03-reference-logit-pin-state-p rom pos s) (not (equal (tp-get :age s) 7))
                  (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (s03-reference-logit-pin-state-p rom pos next)
           (equal (tp-get :index next) (tp-get :index s))
           (equal (tp-get :tape next) (tp-get :tape s))
           (not (s03-reference-retiring-logit-p s))
           (equal (s03-reference-logit-completed-ram rom pos next) (s03-reference-logit-completed-ram rom pos s))
           (equal (s03-reference-logit-clocks-left next) (1- (s03-reference-logit-clocks-left s))))))
  :hints (("Goal"
           :use (s03-a-logit-pin-retires-exactly-when-its-age-is-seven
                 s03-an-uncancelled-service-clock-before-retirement-keeps-the-active-transaction
                 s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit)
           :in-theory (e/d (s03-reference-logit-pin-state-p s03-reference-logit-completed-ram
                            s03-reference-retiring-logit-p s03-reference-logit-clocks-left
                            s03-sampled-latched-transaction-matches-p unsigned-byte-p integer-range-p
                            nfix zp natp)
                           (tp-get ts-cycle tp-decode tp-run-block s03-sampled-decoded-transaction mv-nth))
           :do-not-induct t)))

(local (defthmd s03-the-ready-logit-stores-to-the-declared-row-and-executes-the-next-arithmetic-step
  (let* ((block (s03-reference-head-logit-block pos))
         (index (tp-get :index s))
         (decoded (s03-sampled-decoded-instruction s))
         (value (cadddr (s03-sampled-decoded-transaction rom s)))
         (ram (tp-get :ram s))
         (tape (tp-get :tape s))
         (destination (tp-address (cadar decoded) (cadr decoded))))
    (implies (s03-reference-logit-pin-state-p rom pos s)
      (equal (tp-run-block (- 32768 index) block ram rom tape)
             (tp-run-block (- 32767 index) block (tp-write destination value ram) rom tape))))
  :hints (("Goal"
           :use (s03-the-reference-logit-destination-equals-the-transaction-destination
                 (:instance s03-the-latched-head-logit-transaction-addresses-exactly-its-scheduled-output-row
                            (sampled s))
                 (:instance s03-one-fitted-logit-mac-and-its-remaining-suffix-reproduce-the-same-final-arithmetic
                            (index (tp-get :index s)) (ram (tp-get :ram s)) (tape (tp-get :tape s))))
           :in-theory (e/d (s03-reference-logit-pin-state-p s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                            s03-the-reference-logit-transaction-value-is-the-fourth-field
                            unsigned-byte-p integer-range-p nfix natp car-cons)
                           (tp-get tp-decode tp-write tp-run-block tp-transaction floor mod))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-completed-reference-logit-block-keeps-its-final-ram
  (equal (tp-run-block 0 block ram rom tape) ram)
  :hints (("Goal" :in-theory (enable tp-run-block)))))

(local (defthmd s03-the-ready-logit-block-is-the-final-scheduled-block-and-has-32768-instructions
  (implies (s03-reference-logit-pin-state-p rom pos s)
    (and (consp (tp-get :plan s))
         (equal (tp-count (car (tp-get :plan s))) 32768)
         (equal (cdr (tp-get :plan s)) nil)))
  :hints (("Goal"
           :use ((:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                            (index (tp-get :index s))))
           :in-theory (union-theories '(s03-reference-logit-pin-state-p car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-retiring-reference-logit-pin-preserves-the-completed-arithmetic-and-advances
  (let* ((next (mv-nth 0 (ts-cycle pins edge rom s)))
         (index (tp-get :index s)))
    (implies (and (s03-reference-logit-pin-state-p rom pos s) (equal (tp-get :age s) 7)
                  (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (if (equal index 32767) (not (tp-get :plan next)) (s03-reference-logit-pin-state-p rom pos next))
           (equal (tp-get :index next) (if (equal index 32767) 0 (1+ index)))
           (equal (tp-get :tape next) (tp-get :tape s))
           (equal (s03-reference-retiring-logit-p s) (equal (mod index 64) 63))
           (equal (s03-reference-logit-completed-ram rom pos next) (s03-reference-logit-completed-ram rom pos s))
           (equal (s03-reference-logit-clocks-left next) (1- (s03-reference-logit-clocks-left s))))))
  :hints (("Goal"
           :use (s03-a-logit-pin-retires-exactly-when-its-age-is-seven
                 s03-a-released-reference-retirement-pin-writes-the-decoded-value-and-keeps-the-plan-schedule
                 s03-the-ready-logit-stores-to-the-declared-row-and-executes-the-next-arithmetic-step
                 s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                 (:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng (field :tape))
                 (:instance s03-the-reference-logit-publishes-a-score-on-the-last-mac-clock-of-each-row (sampled s))
                 s03-the-ready-logit-block-is-the-final-scheduled-block-and-has-32768-instructions)
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-logit-pin-state-p s03-reference-logit-completed-ram
                                          s03-reference-logit-clocks-left s03-sampled-latched-transaction-matches-p
                                          s03-a-completed-reference-logit-block-keeps-its-final-ram
                                          unsigned-byte-p integer-range-p nfix zp natp car-cons cdr-cons cons-equal
                                          (:e equal) (:e member-equal) (:e expt) (:e mod) (:e <) (:e binary-+) (:e binary-*) (:e unary--)
                                          associativity-of-+ commutativity-of-+ fold-consts-in-+
                                          distributivity-of-minus-over-+ distributivity)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
