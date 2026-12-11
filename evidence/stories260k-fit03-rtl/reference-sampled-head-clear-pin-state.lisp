(in-package "ACL2")
(include-book "reference-sampled-head-logit-pin-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reference-logit-clear-pin-state-p (rom pos s)
  (and (equal (tp-get :plan s)
              (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)))
       (not (tp-get :tx s))
       (unsigned-byte-p 9 (tp-get :index s))
       (unsigned-byte-p 3 (tp-get :age s))
       (s03-sampled-latched-transaction-matches-p rom s)))

(defund s03-reference-logit-clear-clocks-left (pos s)
  (if (equal (car (tp-get :plan s)) (s03-reference-head-clear-block pos))
      (- (* 8 (- 512 (nfix (tp-get :index s)))) (nfix (tp-get :age s)))
    0))

(defund s03-reference-logit-cleared-ram (rom pos s)
  (if (equal (car (tp-get :plan s)) (s03-reference-head-clear-block pos))
      (tp-run-block (- 512 (nfix (tp-get :index s)))
                    (s03-reference-head-clear-block pos) (tp-get :ram s) rom (tp-get :tape s))
    (tp-get :ram s)))

(local (defthmd s03-the-reference-clear-and-mac-blocks-are-distinct
  (not (equal (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)))
  :hints (("Goal"
           :in-theory (enable s03-reference-head-clear-block s03-reference-head-logit-block
                              tp-head tp-rms tp-block)))))

(local (defthmd s03-the-ready-reference-clear-block-decodes-a-single-copy-instruction
  (implies (s03-reference-logit-clear-pin-state-p rom pos s)
    (and (equal (car (s03-sampled-decoded-transaction rom s)) :copy)
         (equal (tp-count (car (tp-get :plan s))) 512)))
  :hints (("Goal"
           :use ((:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                            (index (nfix (tp-get :index s)))))
           :in-theory (union-theories '(s03-reference-logit-clear-pin-state-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction tp-transaction
                                        car-cons cdr-cons cons-equal (:e equal))
                                     (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-reference-clear-pin-retires-exactly-at-clock-seven
  (implies (s03-reference-logit-clear-pin-state-p rom pos s)
    (equal (s03-reference-clock-retires-instruction-p rom s) (equal (tp-get :age s) 7)))
  :hints (("Goal"
           :use (s03-the-ready-reference-clear-block-decodes-a-single-copy-instruction)
           :in-theory (union-theories '(s03-reference-logit-clear-pin-state-p
                                        s03-reference-clock-retires-instruction-p
                                        s03-sampled-latched-transaction-matches-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        unsigned-byte-p integer-range-p nfix zp natp car-cons
                                        (:e tp-slot) (:e expt) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-logit-clear-pin-before-retirement-keeps-the-completed-clear-computation
  (let ((next (mv-nth 0 (ts-cycle pins edge rom s))))
    (implies (and (s03-reference-logit-clear-pin-state-p rom pos s) (not (equal (tp-get :age s) 7))
                  (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (s03-reference-logit-clear-pin-state-p rom pos next)
           (equal (tp-get :tape next) (tp-get :tape s))
           (equal (s03-reference-logit-cleared-ram rom pos next) (s03-reference-logit-cleared-ram rom pos s))
           (equal (s03-reference-logit-clear-clocks-left pos next) (1- (s03-reference-logit-clear-clocks-left pos s))))))
  :hints (("Goal"
           :use (s03-a-reference-clear-pin-retires-exactly-at-clock-seven
                 s03-an-uncancelled-service-clock-before-retirement-keeps-the-active-transaction
                 s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit)
           :in-theory (e/d (s03-reference-logit-clear-pin-state-p s03-reference-logit-cleared-ram
                            s03-reference-logit-clear-clocks-left s03-sampled-latched-transaction-matches-p
                            unsigned-byte-p integer-range-p nfix zp natp)
                           (tp-get ts-cycle tp-decode tp-run-block s03-sampled-decoded-transaction mv-nth))
           :do-not-induct t)))

(local (defthmd s03-one-scheduled-copy-and-its-suffix-produce-the-completed-logit-clear
  (let* ((index (tp-get :index s))
         (block (s03-reference-head-clear-block pos))
         (decoded (s03-sampled-decoded-instruction s))
         (value (cadddr (s03-sampled-decoded-transaction rom s)))
         (ram (tp-get :ram s))
         (tape (tp-get :tape s)))
    (implies (s03-reference-logit-clear-pin-state-p rom pos s)
      (equal (tp-run-block (- 512 index) block ram rom tape)
             (tp-run-block (- 511 index) block
                           (tp-write (tp-address (cadar decoded) (cadr decoded)) value ram) rom tape))))
  :hints (("Goal"
           :use (s03-the-ready-reference-clear-block-decodes-a-single-copy-instruction)
           :expand ((tp-run-block (- 512 (tp-get :index s))
                                  (s03-reference-head-clear-block pos) (tp-get :ram s) rom (tp-get :tape s)))
           :in-theory (e/d (s03-reference-logit-clear-pin-state-p s03-sampled-decoded-transaction
                            s03-sampled-decoded-instruction tp-transaction unsigned-byte-p integer-range-p nfix zp natp)
                           (tp-run-block tp-read tp-args tp-index tp-address tp-write tp-value tp-decode tp-count tp-get))
           :do-not-induct t))))

(local (defthmd s03-a-completed-logit-clear-block-has-no-remaining-memory-writes
  (equal (tp-run-block 0 block ram rom tape) ram)
  :hints (("Goal" :in-theory (enable tp-run-block)))))

(local (defthmd s03-the-final-clear-retirement-is-index-511
  (implies (integerp index) (equal (equal (1+ index) 512) (equal index 511)))
  :hints (("Goal" :do-not-induct t))))

(defthmd s03-a-released-retiring-logit-clear-pin-keeps-the-clear-computation-and-starts-the-macs-at-the-boundary
  (let* ((next (mv-nth 0 (ts-cycle pins edge rom s)))
         (index (tp-get :index s)))
    (implies (and (s03-reference-logit-clear-pin-state-p rom pos s) (equal (tp-get :age s) 7)
                  (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (if (equal index 511)
               (and (s03-reference-logit-pin-state-p rom pos next)
                    (equal (tp-get :age next) 0) (equal (tp-get :index next) 0))
             (s03-reference-logit-clear-pin-state-p rom pos next))
           (equal (tp-get :tape next) (tp-get :tape s))
           (equal (s03-reference-logit-cleared-ram rom pos next) (s03-reference-logit-cleared-ram rom pos s))
           (equal (s03-reference-logit-clear-clocks-left pos next) (1- (s03-reference-logit-clear-clocks-left pos s))))))
  :hints (("Goal"
           :use (s03-a-reference-clear-pin-retires-exactly-at-clock-seven
                 s03-a-released-reference-retirement-pin-writes-the-decoded-value-and-keeps-the-plan-schedule
                 s03-one-scheduled-copy-and-its-suffix-produce-the-completed-logit-clear
                 s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                 (:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng (field :tape))
                 s03-the-ready-reference-clear-block-decodes-a-single-copy-instruction
                 s03-the-reference-clear-and-mac-blocks-are-distinct
                 (:instance s03-the-final-clear-retirement-is-index-511 (index (tp-get :index s))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-logit-clear-pin-state-p s03-reference-logit-cleared-ram
                                          s03-reference-logit-clear-clocks-left s03-reference-logit-pin-state-p
                                          s03-sampled-latched-transaction-matches-p
                                          s03-a-completed-logit-clear-block-has-no-remaining-memory-writes
                                          unsigned-byte-p integer-range-p nfix zp natp car-cons cdr-cons cons-equal
                                          (:e equal) (:e member-equal) (:e expt) (:e <) (:e binary-+) (:e binary-*) (:e unary--)
                                          associativity-of-+ commutativity-of-+ fold-consts-in-+
                                          distributivity-of-minus-over-+ distributivity)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
