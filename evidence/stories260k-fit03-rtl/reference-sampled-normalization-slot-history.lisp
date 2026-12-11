(in-package "ACL2")
(include-book "reference-sampled-remaining-prefix-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-released-history-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defthmd s03-reference-normalization-history-checks-compose-at-the-actual-reference-boundary
  (b* ((prior-check (s03-reference-prefix-history before edge rom engine prefix untouched))
       (next (s03-sampled-reference-after-pins before edge rom engine)))
    (implies (natp edge)
      (equal (s03-reference-prefix-history (append before after) edge rom engine prefix untouched)
             (and (car prior-check)
                  (s03-reference-prefix-history after (+ edge (len before)) rom next
                    (cdr prior-check) untouched)))))
  :hints (("Goal"
           :induct (s03-reference-prefix-history before edge rom engine prefix untouched)
           :in-theory (e/d (s03-reference-prefix-history s03-sampled-reference-after-pins
                            binary-append len natp)
                           (ts-cycle s03-reference-prefix-after-clock tp-get tp-count
                            s03-sampled-latched-transaction-matches-p
                            s03-sampled-reference-receives-clear-p)))))

(local (defthmd s03-a-reference-normalization-clock-before-its-terminal-age-does-not-retire
  (implies (and (natp (tp-get :age engine))
                (s03-sampled-latched-transaction-matches-p rom engine)
                (< (tp-get :age engine)
                   (1- (tp-slot (car (s03-sampled-decoded-transaction rom engine))))))
    (not (s03-reference-clock-retires-instruction-p rom engine)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-clock-retires-instruction-p
                                        s03-sampled-latched-transaction-matches-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        nfix zp natp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-normalization-history-fits-within-the-current-slot
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) last-age))
    (and (< age last-age) (natp (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) last-age)))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(defthmd s03-released-normalization-pins-before-retirement-validate-the-same-remaining-prefix
  (b* ((age (tp-get :age engine))
       (transaction (s03-sampled-decoded-transaction rom engine)))
    (implies (and (consp prefix)
                  (equal (tp-get :plan engine) (append prefix untouched))
                  (< (nfix (tp-get :index engine)) (tp-count (car prefix)))
                  (natp age) (not (tp-get :tx engine))
                  (s03-sampled-latched-transaction-matches-p rom engine)
                  (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom engine)
                  (<= (+ age (len pins)) (1- (tp-slot (car transaction)))))
      (equal (s03-reference-prefix-history pins edge rom engine prefix untouched) (cons t prefix))))
  :hints (("Goal"
           :induct (s03-reference-prefix-history pins edge rom engine prefix untouched)
           :in-theory (e/d (s03-reference-prefix-history s03-reference-service-prefix-is-released-and-uncancelled-p
                            s03-reference-prefix-after-clock s03-sampled-latched-transaction-matches-p
                            len nfix)
                           (ts-cycle tp-slot tp-get s03-reference-clock-retires-instruction-p
                            s03-sampled-decoded-transaction tp-count
                            s03-sampled-reference-receives-clear-p)))
          ("Subgoal *1/3"
           :use ((:instance s03-a-nonempty-normalization-history-fits-within-the-current-slot
                            (age (tp-get :age engine))
                            (last-age (1- (tp-slot (car (s03-sampled-decoded-transaction rom engine))))))
                 s03-a-reference-normalization-clock-before-its-terminal-age-does-not-retire
                 (:instance s03-an-uncancelled-service-clock-before-retirement-keeps-the-active-transaction
                            (pins (car pins)) (s engine) (marks nil))
                 (:instance s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                            (pins (car pins)) (s engine))))))

(defthmd s03-a-released-normalization-retirement-pin-validates-the-updated-prefix
  (implies (and (consp prefix)
                (equal (tp-get :plan engine) (append prefix untouched))
                (< (nfix (tp-get :index engine)) (tp-count (car prefix)))
                (s03-sampled-latched-transaction-matches-p rom engine)
                (equal (car pin) 1) (not (tp-get :tx engine))
                (not (s03-sampled-reference-receives-clear-p engine)))
    (equal (s03-reference-prefix-history (list pin) edge rom engine prefix untouched)
           (cons t (s03-reference-prefix-after-clock prefix rom engine))))
  :hints (("Goal"
           :use stories260k-fit03-a-released-reference-clock-keeps-the-completed-normalization-prefix-ram
           :expand ((s03-reference-prefix-history (list pin) edge rom engine prefix untouched)
                    (:free (ind after rest)
                      (s03-reference-prefix-history nil ind rom after rest untouched)))
           :in-theory (union-theories '(endp car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-a-released-normalization-singleton-qualifies-its-reset-and-clear-inputs
  (implies (s03-reference-service-prefix-is-released-and-uncancelled-p (list pin) edge rom engine)
    (and (equal (car pin) 1) (not (s03-sampled-reference-receives-clear-p engine))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-service-prefix-is-released-and-uncancelled-p
                                        endp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-reference-slot-validates-its-actual-remaining-normalization-prefix
  (b* ((pins (append before (list pin)))
       (terminal (s03-sampled-reference-after-pins before edge rom engine))
       (age (tp-get :age engine))
       (transaction (s03-sampled-decoded-transaction rom engine)))
    (implies (and (consp prefix)
                  (equal (tp-get :plan engine) (append prefix untouched))
                  (< (nfix (tp-get :index engine)) (tp-count (car prefix)))
                  (natp edge) (natp age) (not (tp-get :tx engine))
                  (s03-sampled-latched-transaction-matches-p rom engine)
                  (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom engine)
                  (<= (+ age (len before)) (1- (tp-slot (car transaction)))))
      (equal (s03-reference-prefix-history pins edge rom engine prefix untouched)
             (cons t (s03-reference-prefix-after-clock prefix rom terminal)))))
  :hints (("Goal"
           :use ((:instance s03-the-reference-release-condition-splits-at-any-history-boundary
                            (prefix before) (suffix (list pin)) (s engine))
                 (:instance s03-a-released-reference-prefix-keeps-its-active-transaction-until-the-retirement-clock
                            (pins before) (s engine))
                 (:instance s03-released-normalization-pins-before-retirement-validate-the-same-remaining-prefix
                            (pins before))
                 (:instance s03-a-released-normalization-singleton-qualifies-its-reset-and-clear-inputs
                            (edge (+ edge (len before))) (engine (s03-sampled-reference-after-pins before edge rom engine)))
                 (:instance s03-a-released-normalization-retirement-pin-validates-the-updated-prefix
                            (edge (+ edge (len before))) (engine (s03-sampled-reference-after-pins before edge rom engine)))
                 (:instance s03-reference-normalization-history-checks-compose-at-the-actual-reference-boundary
                            (after (list pin))))
           :in-theory (union-theories '(binary-append consp-of-append car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
