(in-package "ACL2")
(include-book "reference-sampled-head-finished-row"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(local (defthmd s03-the-logit-block-decoded-store-address-is-the-row
  (equal (nth 2 (tp-transaction (tp-decode (s03-reference-head-logit-block pos) index)
                                ram rom tape))
         (list :logit (floor (nfix index) 64)))
  :hints (("Goal"
           :use (s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule)
           :in-theory (e/d (s03-reference-head-logit-block tp-head tp-rms tp-block tp-decode tp-loop-env
                            tp-product tp-transaction tp-address tp-indices tp-index tp-get)
                           (tp-args tp-value tp-read floor mod))
           :do-not-induct t))))

(defthmd s03-one-fitted-logit-mac-and-its-remaining-suffix-reproduce-the-same-final-arithmetic
  (let* ((block (s03-reference-head-logit-block pos))
         (transaction (tp-transaction (tp-decode block index) ram rom tape))
         (updated (tp-write (list :logit (floor index 64)) (nth 3 transaction) ram)))
    (implies (and (natp index) (< index 32768))
      (equal (tp-run-block (- 32768 index) block ram rom tape)
             (tp-run-block (- 32767 index) block updated rom tape))))
  :hints (("Goal"
           :expand ((tp-run-block (- 32768 index) (s03-reference-head-logit-block pos) ram rom tape))
           :use (s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                 s03-the-logit-block-decoded-store-address-is-the-row)
           :in-theory (e/d (nfix natp zp)
                           (tp-run-block tp-decode tp-count tp-transaction tp-write
                            floor mod s03-reference-head-logit-block))
           :do-not-induct t)))

(local (defthmd s03-a-last-column-index-completes-exactly-its-decoded-row
  (implies (and (natp index) (equal (mod index 64) 63))
    (equal (* 64 (1+ (floor index 64))) (1+ index)))
  :hints (("Goal" :in-theory (e/d (mod) (floor)) :do-not-induct t))))

(defthmd s03-the-last-mac-value-for-a-row-is-its-final-reference-logit
  (let* ((block (s03-reference-head-logit-block pos))
         (row (floor index 64))
         (transaction (tp-transaction (tp-decode block index) ram rom tape))
         (final (tp-run-block (- 32768 index) block ram rom tape)))
    (implies (and (natp index) (< index 32768) (equal (mod index 64) 63))
      (equal (tp-read (list :logit row) final rom tape) (ifix (nth 3 transaction)))))
  :hints (("Goal"
           :use (s03-one-fitted-logit-mac-and-its-remaining-suffix-reproduce-the-same-final-arithmetic
                 s03-a-last-column-index-completes-exactly-its-decoded-row
                 s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                 (:instance floor-bounded-by-/ (x index) (y 64))
                 (:instance s03-the-reference-arithmetic-keeps-each-finished-logit-through-all-the-later-macs
                            (probe (floor index 64)) (remaining (- 32767 index))
                            (ram (tp-write (list :logit (floor index 64))
                                           (nth 3 (tp-transaction (tp-decode (s03-reference-head-logit-block pos) index)
                                                                  ram rom tape))
                                           ram))))
           :in-theory (e/d (s03-a-reference-logit-write-sets-only-its-addressed-logit natp)
                           (tp-run-block tp-decode tp-count tp-transaction tp-write tp-read
                            floor mod s03-reference-head-logit-block))
           :do-not-induct t)))

(local (defun s03-read-logits-through-the-requested-address (probe count)
  (declare (xargs :measure (nfix count)))
  (if (or (zp probe) (zp count))
      nil
    (s03-read-logits-through-the-requested-address (1- probe) (1- count)))))

(defthmd s03-each-index-in-the-reference-score-vector-addresses-its-own-final-logit
  (implies (and (natp probe) (natp count) (<= count 512) (< probe count))
    (equal (nth probe (ts-read-logits count ram rom tape))
           (tp-read (list :logit (+ (- 512 count) probe)) ram rom tape)))
  :hints (("Goal"
           :induct (s03-read-logits-through-the-requested-address probe count)
           :in-theory (e/d (ts-read-logits nth natp) (tp-read))
           :do-not '(generalize))
          ("Subgoal *1/1"
           :expand ((ts-read-logits count ram rom tape)))))
