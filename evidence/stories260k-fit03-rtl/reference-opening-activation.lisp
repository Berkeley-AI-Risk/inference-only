(in-package "ACL2")
(include-book "attention-transactions/attention-transactions" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reference-position-after-token-and-embedding (pos ram rom tape)
  (tp-run-plan (take 2 (tp-position pos)) ram rom tape))

(local (defthmd s03-the-first-position-block-is-the-one-token-load
  (implies (natp pos)
    (equal (tp-run-plan (list (car (tp-position pos))) ram rom tape)
           (tp-write '(:token) (ifix (nth pos tape)) ram)))
  :hints (("Goal"
           :expand ((:free (bl st) (tp-run-block 1 bl st rom tape))
                    (:free (bl st) (tp-run-block 0 bl st rom tape)))
           :in-theory (e/d (tp-position tp-block tp-run-plan tp-run-block tp-count tp-product tp-decode tp-transaction
                            tp-loop-env tp-args tp-address tp-indices tp-index tp-value tp-get tp-read)
                           (tp-layers tp-write))
           :do-not-induct t))))

(local (defthmd s03-an-embedding-transaction-writes-one-coordinate-from-the-current-token
  (implies (natp i)
    (let* ((block (cadr (tp-position pos))) (tx (tp-transaction (tp-decode block i) ram rom tape)))
      (and (equal (nth 2 tx) (list :x i))
           (equal (nth 3 tx) (tp-read (list :rom :emb 0 (tp-read '(:token) ram rom tape) i) ram rom tape)))))
  :hints (("Goal"
           :in-theory (e/d (tp-position tp-block tp-decode tp-transaction tp-args tp-address tp-indices
                            tp-loop-env tp-get tp-product tp-index) (tp-read tp-write tp-layers))
           :do-not-induct t))))

(local (defthmd s03-one-model-vector-write-frames-the-selected-token-and-the-other-activations
  (let ((next (tp-write (list :x i) value ram)))
    (and (equal (tp-read '(:token) next rom tape) (tp-read '(:token) ram rom tape))
         (equal (tp-read (list :x probe) next rom tape)
                (if (equal probe i) (ifix value) (tp-read (list :x probe) ram rom tape)))))
  :hints (("Goal"
           :use ((:instance s14-scratch-read-after-real-m1-write (addr '(:token)) (dst (list :x i)))
                 (:instance s14-scratch-read-after-real-m1-write (addr (list :x probe)) (dst (list :x i))))
           :in-theory (e/d (last butlast) (tp-write tp-read))
           :do-not-induct t))))

(local (defthm s03-the-reference-embedding-span-holds-the-token-and-installs-each-visited-coordinate
  (let ((token (tp-read '(:token) ram rom tape))
       (next (s14-reference-span n i (cadr (tp-position pos)) ram rom tape)))
    (implies (and (natp n) (natp i) (natp probe))
      (and (equal (tp-read '(:token) next rom tape) token)
           (equal (tp-read (list :x probe) next rom tape)
                  (if (and (<= i probe) (< probe (+ i n)))
                      (tp-read (list :rom :emb 0 token probe) ram rom tape)
                    (tp-read (list :x probe) ram rom tape))))))
  :hints (("Goal" :induct (s14-reference-span n i (cadr (tp-position pos)) ram rom tape)
           :in-theory (e/d (s14-reference-span) (tp-position tp-decode tp-transaction tp-read tp-write)))
          ("Subgoal *1/2"
           :use (s03-an-embedding-transaction-writes-one-coordinate-from-the-current-token)
           :in-theory (e/d (s14-reference-span s03-one-model-vector-write-frames-the-selected-token-and-the-other-activations)
                           (tp-position tp-decode tp-transaction tp-read tp-write))))
  :rule-classes nil))

(local (defthmd s03-the-full-opening-plan-is-a-token-load-followed-by-the-sixty-four-embedding-writes
  (implies (natp pos)
    (equal (s03-reference-position-after-token-and-embedding pos ram rom tape)
           (s14-reference-span 64 0 (cadr (tp-position pos))
             (tp-write '(:token) (ifix (nth pos tape)) ram) rom tape)))
  :hints (("Goal"
           :use (s03-the-first-position-block-is-the-one-token-load)
           :expand ((:free (rest) (take 2 rest)) (:free (rest) (take 1 rest))
                    (:free (block st) (tp-run-block 0 block st rom tape)))
           :in-theory (e/d (s03-reference-position-after-token-and-embedding tp-run-plan s14-reference-span-is-the-m1-block-suffix
                            tp-position tp-block tp-count tp-product)
                           (tp-run-block tp-layers tp-decode tp-transaction tp-read tp-write s14-reference-span))
           :do-not-induct t))))

(defthm stories260k-fit03-the-reference-opening-plan-has-the-tape-token-and-all-sixty-four-trained-activations
  (let* ((next (s03-reference-position-after-token-and-embedding pos ram rom tape))
         (token (ifix (nth pos tape))))
    (implies (and (natp pos) (natp probe) (< probe 64))
      (and (equal (tp-read '(:token) next rom tape) token)
           (equal (tp-read (list :x probe) next rom tape)
                  (tp-read (list :rom :emb 0 token probe) ram rom tape)))))
  :hints (("Goal"
           :use (s03-the-full-opening-plan-is-a-token-load-followed-by-the-sixty-four-embedding-writes
                 (:instance s03-the-reference-embedding-span-holds-the-token-and-installs-each-visited-coordinate
                            (n 64) (i 0) (ram (tp-write '(:token) (ifix (nth pos tape)) ram)))
                 (:instance s14-scratch-read-after-real-m1-write (addr '(:token)) (dst '(:token))
                            (value (ifix (nth pos tape))))
                 (:instance s14-rom-read-ignores-any-m1-write (addr (list :rom :emb 0 (ifix (nth pos tape)) probe))
                            (dst '(:token)) (value (ifix (nth pos tape)))))
           :in-theory (e/d (last butlast) (s03-reference-position-after-token-and-embedding tp-position tp-read tp-write s14-reference-span))
           :do-not-induct t))
  :rule-classes nil)
