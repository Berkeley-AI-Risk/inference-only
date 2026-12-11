(in-package "ACL2")
(include-book "reference-sampled-head-ordered-work"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-reference-head-mac-clock-effects (rom s)
  (let* ((age (tp-get :age s)) (owner (tp-get :owner s))
         (tx (s03-sampled-decoded-transaction rom s))
         (args (cadr tx)) (dst (nth 2 tx)) (value (nth 3 tx)) (row (cadr dst)))
    (cond ((equal age 0) (tp-reads args owner))
          ((equal age 2) (list (list :issue owner :mac args dst)))
          ((equal age 7)
           (let ((write (list :write owner dst value)))
             (if (equal (mod (tp-get :index s) 64) 63)
                 (mv-let (next effects commit) (ts-core-clock rom s)
                   (declare (ignore effects commit))
                   (list write (list :score-store owner row value)
                         (list :score-maximum owner row value (tp-get :maximum next))))
               (list write))))
          (t nil))))

(local (defthmd s03-the-valid-tied-mac-uses-its-decoded-transaction-at-every-age
  (implies (s03-reference-logit-pin-state-p rom pos s)
    (and (equal (car (s03-sampled-decoded-transaction rom s)) :mac)
         (equal (car (nth 2 (s03-sampled-decoded-transaction rom s))) :logit)
         (equal (if (zp (nfix (tp-get :age s))) (s03-sampled-decoded-transaction rom s) (tp-get :txn s))
                (s03-sampled-decoded-transaction rom s))))
  :hints (("Goal"
           :use ((:instance s03-the-latched-head-logit-transaction-addresses-exactly-its-scheduled-output-row
                            (sampled s)))
           :in-theory (union-theories '(s03-reference-logit-pin-state-p s03-sampled-latched-transaction-matches-p
                                        unsigned-byte-p integer-range-p nfix natp zp nth car-cons cdr-cons
                                        (:e binary-+) (:e zp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-reference-tied-logit-clock-has-the-exact-ordered-fetch-issue-write-and-score-events
  (implies (s03-reference-logit-pin-state-p rom pos s)
    (equal (mv-nth 1 (ts-core-clock rom s)) (s03-reference-head-mac-clock-effects rom s)))
  :hints (("Goal"
           :use (s03-the-valid-tied-mac-uses-its-decoded-transaction-at-every-age
                 (:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                            (index (tp-get :index s)))
                 s03-the-reference-core-reports-and-stores-each-retiring-logit-in-its-own-row)
           :in-theory (union-theories '(s03-reference-head-mac-clock-effects s03-reference-logit-pin-state-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        s03-reference-retiring-logit-p ts-core-clock
                                        unsigned-byte-p integer-range-p nfix natp zp mv-nth binary-append car-cons cdr-cons
                                        (:e tp-slot) (:e member-equal) (:e endp) (:e binary-+) (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
