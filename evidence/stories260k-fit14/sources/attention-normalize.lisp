(in-package "ACL2")
(include-book "attention-heads" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm s14-pairs-ignore-attention-output-stores
 (equal (s14-attention-pairs n j h k ell (tp-write (list :att i) value ram) rom tape)
        (s14-attention-pairs n j h k ell ram rom tape))
 :hints (("Goal" :induct (s14-attention-pairs n j h k ell ram rom tape)
          :in-theory (e/d (s14-attention-pairs) (tp-read tp-write floor)))))
(defthmd s14-attention-clear-transaction
 (implies (natp i)
 (equal (tp-transaction (tp-decode (nth 6 (tp-attend ell pos)) i) ram rom tape)
        (list :copy '((:immediate 0)) (list :att i) 0)))
 :hints (("Goal" :in-theory (e/d (tp-attend tp-block tp-decode tp-loop-env tp-product tp-transaction
                         tp-address tp-index tp-indices tp-args tp-value) (tp-read floor mod))
          :do-not-induct t)))
(local (defun s14-att-clear-order (n i ram)
 (if (zp n) ram (s14-att-clear-order (1- n) (1+ i) (tp-write (list :att i) 0 ram)))))
(defthmd s14-attention-clear-span-preserves-denominators-and-source-pairs
 (implies (and (natp i) (natp n) (natp q))
  (let ((out (s14-reference-span n i (nth 6 (tp-attend ell pos)) ram rom tape)))
   (and (equal (tp-read (list :att q) out rom tape)
               (if (and (<= i q) (< q (+ i n))) 0 (tp-read (list :att q) ram rom tape)))
        (equal (tp-read (list :sum h) out rom tape) (tp-read (list :sum h) ram rom tape))
        (equal (s14-attention-pairs cnt j h k ell out rom tape) (s14-attention-pairs cnt j h k ell ram rom tape)))))
 :hints (("Goal" :induct (s14-att-clear-order n i ram)
  :in-theory (e/d (s14-reference-span s14-attention-clear-transaction)
                        (s14-attention-pairs tp-read tp-write tp-decode tp-transaction tp-attend)))
         ("Subgoal *1/2" :expand ((:free (b) (s14-reference-span n i b ram rom tape)))
          :cases ((equal i q)) :do-not-induct t)))
(defthmd s14-real-attention-clears-all-coordinates-before-weighted-macs
 (implies (and (natp q) (< q 64) (natp pos))
  (let* ((block (nth 6 (tp-attend ell pos))) (out (tp-run-block (tp-count block) block ram rom tape)))
   (and (equal (tp-read (list :att q) out rom tape) 0)
        (equal (tp-read (list :sum h) out rom tape) (tp-read (list :sum h) ram rom tape))
        (equal (s14-attention-pairs cnt j h k ell out rom tape) (s14-attention-pairs cnt j h k ell ram rom tape)))))
 :hints (("Goal" :use ((:instance s14-attention-clear-span-preserves-denominators-and-source-pairs (n 64) (i 0)))
           :in-theory (e/d (s14-reference-span-is-the-m1-block-suffix)
                     (tp-read tp-run-block tp-count s14-attention-pairs s14-reference-span tp-attend))
           :do-not-induct t)))
(defun s14-att-normalized-source (q ram rom tape)
 (s14-m1-op :div (tp-read (list :att q) ram rom tape)
                 (tp-read (list :sum (floor q 8)) ram rom tape) 0))
(defthmd s14-attention-div-transaction-selects-its-own-head
 (implies (natp i)
  (let* ((dst (list :att i)) (den (list :sum (floor i 8))) (a (tp-read dst ram rom tape)) (d (tp-read den ram rom tape)))
    (equal (tp-transaction (tp-decode (nth 8 (tp-attend ell pos)) i) ram rom tape)
           (list :div (list (list dst a) (list den d)) dst (s14-att-normalized-source i ram rom tape)))))
 :hints (("Goal" :in-theory (e/d (s14-att-normalized-source s14-m1-op tp-value tp-attend tp-block tp-decode tp-loop-env
                          tp-product tp-transaction tp-address tp-index tp-indices tp-args)
                            (tp-read floor mod round)) :do-not-induct t)))
(local (defun s14-quotient-order (n i ram rom tape)
 (if (zp n) ram
 (s14-quotient-order (1- n) (1+ i) (tp-write (list :att i) (s14-att-normalized-source i ram rom tape) ram) rom tape))))
(defthm s14-quotient-reads-ignore-other-coordinate-writes
 (implies (not (equal q i))
  (equal (s14-att-normalized-source q (tp-write (list :att i) v ram) rom tape)
         (s14-att-normalized-source q ram rom tape)))
 :hints (("Goal" :in-theory (e/d (s14-att-normalized-source) (s14-m1-op tp-read tp-write floor)))))
(defthm s14-quotient-is-integral
 (integerp (s14-att-normalized-source i ram rom tape))
 :hints (("Goal" :in-theory (e/d (s14-att-normalized-source) (s14-m1-op tp-read floor))))
 :rule-classes :type-prescription)
(defthmd s14-quantizing-attention-changes-only-addressed-lanes
 (implies (and (natp i) (natp n) (natp q))
  (let* ((block (nth 8 (tp-attend ell pos))) (out (s14-reference-span n i block ram rom tape)))
   (equal (tp-read (list :att q) out rom tape)
          (if (and (<= i q) (< q (+ i n))) (s14-att-normalized-source q ram rom tape)
                                           (tp-read (list :att q) ram rom tape)))))
 :hints (("Goal" :induct (s14-quotient-order n i ram rom tape)
        :in-theory (e/d (s14-reference-span s14-attention-div-transaction-selects-its-own-head)
               (s14-att-normalized-source tp-read tp-write tp-decode tp-transaction tp-attend)))
         ("Subgoal *1/2" :expand ((:free (b) (s14-reference-span n i b ram rom tape)))
          :cases ((equal q i)) :do-not-induct t)))
(defthmd s14-complete-attention-div-block-selects-the-head-sum
 (implies (and (natp h) (< h 8) (natp k) (< k 8) (natp pos))
  (let* ((q (+ (* 8 h) k)) (b (nth 8 (tp-attend ell pos))) (out (tp-run-block (tp-count b) b ram rom tape)))
   (equal (tp-read (list :att q) out rom tape)
     (s14-m1-op :div (tp-read (list :att q) ram rom tape) (tp-read (list :sum h) ram rom tape) 0))))
 :hints (("Goal" :use ((:instance s14-quantizing-attention-changes-only-addressed-lanes (n 64) (i 0) (q (+ (* 8 h) k)))
                          (:instance s14-row-major-digits (cols 8) (r h) (j k)))
         :in-theory (e/d (s14-att-normalized-source s14-reference-span-is-the-m1-block-suffix)
                     (tp-read tp-count tp-run-block s14-m1-op s14-reference-span tp-attend floor))
         :do-not-induct t)))
(defun s14-attention-score-suffix-state (n ell pos ram rom tape)
  (if (zp n) ram
   (let ((bl (nth (+ 4 n) (tp-attend ell pos))))
    (tp-run-block (tp-count bl) bl (s14-attention-score-suffix-state (1- n) ell pos ram rom tape) rom tape))))
(defthmd s14-last-four-real-attention-blocks
 (equal (tp-run-plan (nthcdr 5 (tp-attend ell pos)) ram rom tape)
        (s14-attention-score-suffix-state 4 ell pos ram rom tape))
 :hints (("Goal" :expand ((:free (n) (s14-attention-score-suffix-state n ell pos ram rom tape)))
          :in-theory (e/d (tp-run-plan tp-attend tp-block nthcdr s14-attention-score-suffix-state)
                     (tp-run-block tp-count s14-reference-span-is-the-m1-block-suffix)))))
(defthm s14-attention-model-pair-length
 (equal (len (s14-attention-model-pairs n j h k ell ram rom tape)) (nfix n))
 :hints (("Goal" :induct (s14-attention-model-pairs n j h k ell ram rom tape)
          :in-theory (e/d (s14-attention-model-pairs) (s14-exp-selected-by-score tp-read floor)))))
(defthmd s14-real-attention-suffix-returns-the-model-ratio
 (implies (and (natp h) (< h 8) (natp k) (< k 8) (natp pos) (natp ell)
               (equal (tp-read (list :sum h) ram rom tape) 0))
  (let* ((q (+ (* 8 h) k)) (pairs (s14-attention-model-pairs (1+ pos) 0 h k ell ram rom tape))
         (pre-div (s14-attention-score-suffix-state 3 ell pos ram rom tape))
         (out (tp-run-plan (nthcdr 5 (tp-attend ell pos)) ram rom tape))
         (sum (s14-probability-scan pairs 0)) (dot (s14-dot-scan pairs 0)))
    (and (equal (tp-read (list :sum h) pre-div rom tape) sum)
         (equal (tp-read (list :att q) pre-div rom tape) dot)
         (equal (tp-read (list :att q) out rom tape) (s14-m1-op :div dot sum 0)))))
 :hints (("Goal" :use (s14-last-four-real-attention-blocks
        s14-full-real-lut-and-sum-block-shares-each-heads-stored-probabilities
        (:instance s14-real-attention-clears-all-coordinates-before-weighted-macs
                   (q (+ (* 8 h) k)) (cnt (1+ pos)) (j 0)
                   (ram (s14-attention-score-suffix-state 1 ell pos ram rom tape)))
        (:instance s14-complete-real-value-block-computes-all-weighted-dots
                   (ram (s14-attention-score-suffix-state 2 ell pos ram rom tape)))
        (:instance s14-complete-attention-div-block-selects-the-head-sum
                   (ram (s14-attention-score-suffix-state 3 ell pos ram rom tape))))
        :expand ((:free (n) (s14-attention-score-suffix-state n ell pos ram rom tape)))
        :in-theory (disable tp-run-plan tp-run-block tp-count tp-attend tp-read s14-attention-pairs s14-attention-model-pairs
                   s14-dot-scan s14-probability-scan s14-m1-op s14-attention-score-suffix-state nth nthcdr)
        :do-not-induct t)))
(defthm s14-four-real-attention-blocks-produce-positive-sum-and-a16-coordinate
 (implies (and (natp h) (< h 8) (natp k) (< k 8) (natp pos) (< pos 128) (natp ell)
               (equal (tp-read (list :sum h) ram rom tape) 0)
               (s14-attention-inputsp (s14-attention-model-pairs (1+ pos) 0 h k ell ram rom tape)))
  (let* ((q (+ (* 8 h) k)) (pre-div (s14-attention-score-suffix-state 3 ell pos ram rom tape))
         (out (tp-run-plan (nthcdr 5 (tp-attend ell pos)) ram rom tape))
         (sum (tp-read (list :sum h) pre-div rom tape)) (dot (tp-read (list :att q) pre-div rom tape))
         (value (tp-read (list :att q) out rom tape)))
    (and (posp sum) (signed-byte-p 40 sum) (signed-byte-p 56 dot)
         (equal value (s14-m1-op :div dot sum 0)) (signed-byte-p 16 value))))
 :hints (("Goal" :use (s14-real-attention-suffix-returns-the-model-ratio
           (:instance s14-m1-attention-prefix-and-normalized-coordinate-fit
              (pairs (s14-attention-model-pairs (1+ pos) 0 h k ell ram rom tape))))
  :expand ((s14-attention-model-pairs (1+ pos) 0 h k ell ram rom tape))
  :in-theory (disable s14-attention-model-pairs s14-attention-inputsp tp-read tp-run-plan tp-attend
                      s14-dot-scan s14-probability-scan s14-attention-score-suffix-state
                      s14-m1-op signed-byte-p posp s14-exp-selected-by-score floor nthcdr)
  :do-not-induct t))
 :rule-classes nil)
