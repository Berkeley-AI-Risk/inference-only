(in-package "ACL2")
(include-book "reference-sampled-head-score-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local (defthm s03-integer-index-selects-the-sole-instruction-in-a-head-block
  (implies (integerp index)
    (and (equal (mod index 1) 0) (equal (floor index 1) index)))
  :hints (("Goal" :in-theory (enable mod floor)))))
(local (defthm s03-the-logit-column-remainder-is-integral
  (implies (integerp index) (integerp (mod index 64)))
  :hints (("Goal" :in-theory (enable mod)))))

(local (defthm s03-the-logit-column-remainder-is-nonnegative
  (implies (integerp index) (<= 0 (mod index 64)))
  :hints (("Goal"
           :use ((:instance mod-type (x index) (y 64)))
           :in-theory (disable mod-type mod floor)))))

(defund s03-reference-head-clear-block (pos)
  (nth 4 (tp-head pos)))

(defund s03-reference-head-logit-block (pos)
  (nth 5 (tp-head pos)))

(defthmd s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
  (and (equal (tp-count (s03-reference-head-clear-block pos)) 512)
       (equal (tp-count (s03-reference-head-logit-block pos)) 32768)
       (equal (caar (tp-decode (s03-reference-head-clear-block pos) index)) :copy)
       (equal (caar (tp-decode (s03-reference-head-logit-block pos) index)) :mac)
       (equal (tp-get 'i (cadr (tp-decode (s03-reference-head-logit-block pos) index)))
              (floor (nfix index) 64))
       (equal (tp-get 'j (cadr (tp-decode (s03-reference-head-logit-block pos) index)))
              (mod (nfix index) 64)))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-head-clear-block s03-reference-head-logit-block
                            tp-head tp-rms tp-block tp-count tp-product tp-decode tp-loop-env tp-get)
                           (floor mod))
           :do-not-induct t)))

(defthmd s03-the-latched-head-logit-transaction-addresses-exactly-its-scheduled-output-row
  (let* ((index (tp-get :index sampled))
         (transaction (s03-sampled-decoded-transaction rom sampled)))
    (implies (equal (car (tp-get :plan sampled)) (s03-reference-head-logit-block pos))
      (and (equal (car transaction) :mac)
           (equal (nth 2 transaction) (list :logit (floor (nfix index) 64))))))
  :hints (("Goal"
           :use ((:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                            (index (tp-get :index sampled))))
           :in-theory (e/d (s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                            s03-reference-head-logit-block tp-head tp-rms tp-block tp-decode tp-loop-env
                            tp-product tp-transaction tp-address tp-indices tp-index tp-get)
                           (tp-args tp-value tp-read floor mod))
           :do-not-induct t)))

(defthmd s03-the-reference-logit-publishes-a-score-on-the-last-mac-clock-of-each-row
  (let ((index (tp-get :index sampled)))
    (implies (and (equal (car (tp-get :plan sampled)) (s03-reference-head-logit-block pos))
                  (s03-sampled-latched-transaction-matches-p rom sampled)
                  (not (zp (tp-get :age sampled))))
      (and (equal (s03-reference-retiring-logit-p sampled)
                  (and (equal (nfix (tp-get :age sampled)) 7)
                       (equal (mod (nfix index) 64) 63)))
           (equal (cadr (nth 2 (tp-get :txn sampled))) (floor (nfix index) 64)))))
  :hints (("Goal"
           :use (s03-the-latched-head-logit-transaction-addresses-exactly-its-scheduled-output-row
                 (:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                            (index (nfix (tp-get :index sampled)))))
           :in-theory (union-theories '(s03-reference-retiring-logit-p s03-sampled-latched-transaction-matches-p
                                        s03-sampled-decoded-instruction
                                        car-cons cdr-cons nfix (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
