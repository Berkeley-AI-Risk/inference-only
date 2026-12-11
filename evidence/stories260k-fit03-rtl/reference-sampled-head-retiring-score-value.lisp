(in-package "ACL2")
(include-book "reference-sampled-head-logit-arithmetic"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local (defthm s03-an-addressed-reference-operand-is-an-integer
  (integerp (tp-read address ram rom tape))
  :hints (("Goal" :in-theory (e/d (tp-read) (tp-get))))))

(local (defthm s03-a-decoded-coordinate-is-an-integer
  (integerp (tp-index x env))
  :hints (("Goal" :in-theory (e/d (tp-index mod) (tp-get))))))

(local (defthmd s03-each-available-reference-mac-operand-is-an-integer
  (implies (and (natp n) (< n (len operands)))
    (integerp (cadr (nth n (tp-args operands env ram rom tape)))))
  :hints (("Goal"
           :induct (nth n operands)
           :in-theory (e/d (tp-args nth len) (tp-read tp-index tp-address))))))

(local (defthm s03-an-integral-logit-index-selects-the-only-instruction-in-its-block
  (implies (integerp index) (equal (mod index 1) 0))
  :hints (("Goal" :in-theory (enable floor mod)))))

(local (defthmd s03-the-three-reference-mac-operands-are-integers
  (implies (equal (len operands) 3)
    (and (integerp (cadar (tp-args operands env ram rom tape)))
         (integerp (cadadr (tp-args operands env ram rom tape)))
         (integerp (cadr (nth 2 (tp-args operands env ram rom tape))))))
  :hints (("Goal"
           :use ((:instance s03-each-available-reference-mac-operand-is-an-integer (n 0))
                 (:instance s03-each-available-reference-mac-operand-is-an-integer (n 1))
                 (:instance s03-each-available-reference-mac-operand-is-an-integer (n 2)))
           :in-theory (e/d (nth) (tp-args tp-read tp-index tp-address))
           :do-not-induct t))))

(local (defthmd s03-a-scheduled-logit-mac-computes-an-integer-before-the-compiler-width-cut
  (integerp (nth 3 (tp-transaction (tp-decode (s03-reference-head-logit-block pos) index)
                                   ram rom tape)))
  :hints (("Goal"
           :use ((:instance s03-the-three-reference-mac-operands-are-integers
                            (operands (cddar (tp-decode (s03-reference-head-logit-block pos) index)))
                            (env (cadr (tp-decode (s03-reference-head-logit-block pos) index)))))
           :in-theory (e/d (s03-reference-head-logit-block tp-head tp-rms tp-block tp-decode tp-loop-env
                            tp-product tp-transaction tp-value nth)
                           (tp-args tp-read tp-index tp-address tp-get floor mod))
           :do-not-induct t))))

(local (defthmd s03-a-scheduled-logit-row-is-within-the-512-output-addresses
  (implies (unsigned-byte-p 15 index)
    (and (natp (floor index 64)) (< (floor index 64) 512)))
  :hints (("Goal"
           :use ((:instance floor-bounded-by-/ (x index) (y 64)))
           :in-theory (e/d (unsigned-byte-p integer-range-p natp) (floor floor-bounded-by-/))
           :do-not-induct t))))

(defthmd s03-the-value-of-the-last-latched-mac-is-exactly-the-completed-reference-score-at-its-row
  (let* ((index (tp-get :index s))
         (row (floor index 64))
         (tape (tp-get :tape s))
         (ram (tp-get :ram s))
         (block (s03-reference-head-logit-block pos))
         (final (tp-run-block (- 32768 index) block ram rom tape)))
    (implies (and (equal (car (tp-get :plan s)) block)
                  (unsigned-byte-p 15 index) (equal (mod index 64) 63)
                  (equal (tp-get :age s) 7) (s03-sampled-latched-transaction-matches-p rom s))
      (equal (nth 3 (tp-get :txn s)) (nth row (ts-read-logits 512 final rom tape)))))
  :hints (("Goal"
           :use ((:instance s03-a-scheduled-logit-mac-computes-an-integer-before-the-compiler-width-cut
                            (index (tp-get :index s)) (ram (tp-get :ram s)) (tape (tp-get :tape s)))
                 (:instance s03-a-scheduled-logit-row-is-within-the-512-output-addresses
                            (index (tp-get :index s)))
                 (:instance s03-the-last-mac-value-for-a-row-is-its-final-reference-logit
                            (index (tp-get :index s)) (ram (tp-get :ram s)) (tape (tp-get :tape s)))
                 (:instance s03-each-index-in-the-reference-score-vector-addresses-its-own-final-logit
                            (count 512) (tape (tp-get :tape s)) (probe (floor (tp-get :index s) 64))
                            (ram (tp-run-block (- 32768 (tp-get :index s))
                                               (s03-reference-head-logit-block pos) (tp-get :ram s)
                                               rom (tp-get :tape s)))))
           :in-theory (e/d (s03-sampled-latched-transaction-matches-p s03-sampled-decoded-transaction
                            s03-sampled-decoded-instruction unsigned-byte-p integer-range-p ifix nfix natp zp)
                           (tp-get tp-run-block tp-transaction tp-decode tp-read ts-read-logits nth floor mod))
           :do-not-induct t)))
