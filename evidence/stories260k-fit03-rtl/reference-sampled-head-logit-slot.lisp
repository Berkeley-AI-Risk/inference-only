(in-package "ACL2")
(include-book "reference-sampled-head-retirement-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-decoded-reference-transaction-stores-to-its-decoded-address
  (equal (nth 2 (s03-sampled-decoded-transaction rom s))
         (let ((instruction (s03-sampled-decoded-instruction s)))
           (tp-address (cadar instruction) (cadr instruction))))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-decoded-transaction tp-transaction)
                           (tp-address tp-read tp-args tp-value s03-sampled-decoded-instruction))
           :do-not-induct t))))

(local (defthmd s03-the-seventh-head-mac-clock-is-the-retirement-clock
  (implies (and (equal (tp-get :age s) 7)
                (equal (car (s03-sampled-decoded-transaction rom s)) :mac)
                (s03-sampled-latched-transaction-matches-p rom s))
    (s03-reference-clock-retires-instruction-p rom s))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-clock-retires-instruction-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        s03-sampled-latched-transaction-matches-p
                                        (:e nfix) (:e zp) (:e tp-slot) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-transaction-value-is-the-fourth-field
  (equal (nth 3 transaction) (cadddr transaction))
  :hints (("Goal" :in-theory (enable nth)))))

(make-event
  (let* ((before '(s03-sampled-reference-after-pins hold edge rom s))
         (close '(ts-cycle last-pins (+ 7 edge) rom
                           (s03-sampled-reference-after-pins hold edge rom s)))
         (next `(mv-nth 0 ,close))
         (events `(mv-nth 1 ,close)))
    `(defthmd s03-a-released-eight-pin-reference-logit-slot-executes-its-staged-mac-and-emits-the-final-column-score
       (let* ((plan (tp-get :plan s))
              (index (nfix (tp-get :index s)))
              (row (floor index 64))
              (frame-end (equal index 32767))
              (transaction (s03-sampled-decoded-transaction rom s))
              (value (nth 3 transaction)))
         (implies (and (consp plan) (equal (car plan) (s03-reference-head-logit-block pos))
                       (equal (tp-get :age s) 0) (not (tp-get :tx s))
                       (equal (len hold) 7)
                       (s03-reference-service-prefix-is-released-and-uncancelled-p hold edge rom s)
                       (equal (car last-pins) 1) (not (s03-sampled-reference-receives-clear-p ,before)))
           (and (equal (tp-get :ram ,next) (tp-write (list :logit row) value (tp-get :ram s)))
                (equal (tp-get :age ,next) 0)
                (equal (tp-get :index ,next) (if frame-end 0 (1+ index)))
                (equal (tp-get :plan ,next) (if frame-end (cdr plan) plan))
                (equal (s03-reference-retiring-logit-p ,before) (equal (mod index 64) 63))
                (implies (equal (mod index 64) 63)
                  (and (equal ,events
                              (list (list :write (tp-get :owner s) (list :logit row) value)
                                    (list :score-store (tp-get :owner s) row value)
                                    (list :score-maximum (tp-get :owner s) row value (tp-get :maximum ,next))))
                       (equal (ts-row row ,next) (ifix value)))))))
       :hints (("Goal"
                :use ((:instance s03-the-latched-head-logit-transaction-addresses-exactly-its-scheduled-output-row (sampled s))
                      s03-the-decoded-reference-transaction-stores-to-its-decoded-address
                      (:instance s03-the-decoded-reference-transaction-stores-to-its-decoded-address (s ,before))
                      (:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                                 (index (tp-get :index s)))
                      (:instance s03-a-released-reference-prefix-keeps-its-active-transaction-until-the-retirement-clock
                                 (pins hold))
                      (:instance s03-the-seventh-head-mac-clock-is-the-retirement-clock (s ,before))
                      (:instance s03-a-released-reference-retirement-pin-writes-the-decoded-value-and-keeps-the-plan-schedule
                                 (pins last-pins) (edge (+ 7 edge)) (s ,before))
                      (:instance s03-the-reference-logit-publishes-a-score-on-the-last-mac-clock-of-each-row
                                 (sampled ,before))
                      (:instance s03-an-uncancelled-sampled-service-pin-reports-and-stores-the-retiring-logit
                                 (pins last-pins) (edge (+ 7 edge)) (sampled ,before)
                                 (probe (floor (nfix (tp-get :index s)) 64))))
                :in-theory (set-difference-theories
                            (union-theories '(s03-sampled-latched-transaction-matches-p
                                             s03-the-transaction-value-is-the-fourth-field
                                             car-cons cdr-cons (:e natp) (:e nfix) (:e zp) (:e tp-slot)
                                             (:e equal) (:e binary-+) (:e unary--) (:e <) (:e floor) (:e mod))
                                            (theory 'minimal-theory))
                            '(mv-nth))
                :do-not '(preprocess)
                :do-not-induct t)))))
