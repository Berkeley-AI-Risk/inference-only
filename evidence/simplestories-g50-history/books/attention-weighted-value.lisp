(in-package "SV")

(include-book "attention-probability-round" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-attention-probability-at (index terms)
  (fq468-attention-probability (nfix (nth index terms))
                               (fq468-attention-exp-sum (len terms) terms)))

(defun fq468-attention-probability-mass (count terms)
  (if (zp count)
      0
    (+ (fq468-attention-probability-mass (1- count) terms)
       (fq468-attention-probability-at (1- count) terms))))

(local (defthm fq468-attention-probability-mass-is-bounded-by-the-exact-prefix-plus-rounding
  (implies (and (natp count) (posp (len terms)) (<= count (len terms))
                (fq468-attention-exp-terms-legal terms))
           (<= (fq468-attention-probability-mass count terms)
               (+ (/ (* 32767 (fq468-attention-exp-sum count terms))
                     (fq468-attention-exp-sum (len terms) terms))
                  (* 1/2 count))))
  :hints (("Goal"
           :induct (fq468-attention-exp-sum count terms)
           :in-theory (disable fq468-attention-exp-terms-legal fq468-attention-probability-at nth))
          ("Subgoal *1/2"
           :use ((:instance fq468-attention-probability-round-increases-by-at-most-half
                            (term (nfix (nth (1- count) terms))) (denominator (fq468-attention-exp-sum (len terms) terms)))
                 (:instance fq468-attention-positive-exponential-prefix-fits-its-denominator (count (len terms))))
           :in-theory (e/d (fq468-attention-probability-at distributivity)
                           (fq468-attention-exp-terms-legal nth))))
  :rule-classes nil))

(local (defthm fq468-attention-exp-prefix-is-bounded-by-its-total
  (implies (and (natp count) (natp total) (<= count total))
           (<= (fq468-attention-exp-sum count terms) (fq468-attention-exp-sum total terms)))
  :hints (("Goal" :induct (fq468-attention-exp-sum total terms)
           :in-theory (disable nth)))
  :rule-classes nil))

(local (defthm fq468-attention-multiplying-by-a-nonnegative-factor-preserves-an-upper-bound
  (implies (and (rationalp a) (rationalp b) (rationalp scale) (<= a b) (<= 0 scale))
           (<= (* scale a) (* scale b)))
  :hints (("Goal" :nonlinearp t :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-attention-exact-prefix-mass-is-at-most-32767
  (implies (and (natp prefix) (posp total) (<= prefix total))
           (<= (* 32767 prefix (/ total)) 32767))
  :hints (("Goal"
           :use ((:instance fq468-attention-multiplying-by-a-nonnegative-factor-preserves-an-upper-bound
                            (a prefix) (b total) (scale (* 32767 (/ total)))))
           :nonlinearp t :do-not-induct t))
  :rule-classes nil))

(defthm fq468-attention-rounded-probability-prefix-mass-is-at-most-33791
  (implies (and (natp count) (posp (len terms)) (<= count (len terms)) (<= (len terms) 2048)
                (fq468-attention-exp-terms-legal terms))
           (<= (fq468-attention-probability-mass count terms) 33791))
  :hints (("Goal"
           :use (fq468-attention-probability-mass-is-bounded-by-the-exact-prefix-plus-rounding
                 (:instance fq468-attention-exp-prefix-is-bounded-by-its-total (total (len terms)))
                 (:instance fq468-attention-positive-exponential-prefix-fits-its-denominator (count (len terms)))
                 (:instance fq468-attention-exact-prefix-mass-is-at-most-32767
                            (prefix (fq468-attention-exp-sum count terms))
                            (total (fq468-attention-exp-sum (len terms) terms))))
           :in-theory (disable fq468-attention-probability-mass fq468-attention-exp-sum
                               fq468-attention-exp-terms-legal acl2::<-*-/-right-commuted
                               acl2::*-preserves->=-for-nonnegatives
                               acl2::<-*-left-cancel acl2::<-*-right-cancel)
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-attention-weighted-value-prefix (count terms aligned-values)
  (if (zp count)
      0
    (+ (fq468-attention-weighted-value-prefix (1- count) terms aligned-values)
       (* (fq468-attention-probability-at (1- count) terms) (ifix (nth (1- count) aligned-values))))))

(defun fq468-attention-aligned-values-legal (values)
  (if (endp values)
      t
    (and (integerp (car values)) (<= -32767 (car values)) (<= (car values) 32767)
         (fq468-attention-aligned-values-legal (cdr values)))))

(local (defthm fq468-attention-aligned-lane-is-legal
  (implies (and (natp index) (fq468-attention-aligned-values-legal values))
           (and (<= -32767 (ifix (nth index values))) (<= (ifix (nth index values)) 32767)))
  :hints (("Goal" :induct (nth index values)))
  :rule-classes nil))

(local (defthm fq468-attention-position-probability-is-nonnegative
  (implies (and (natp index) (< index (len terms)) (<= (len terms) 2048)
                (fq468-attention-exp-terms-legal terms))
           (natp (fq468-attention-probability-at index terms)))
  :hints (("Goal"
           :use (fq468-attention-probability-operand-bounds
                 (:instance fq468-attention-probability-rounding-is-nonnegative-and-bounded
                            (term (nfix (nth index terms))) (denominator (fq468-attention-exp-sum (len terms) terms))))
           :in-theory (e/d (fq468-attention-probability-at)
                           (fq468-attention-exp-terms-legal fq468-attention-probability fq468-attention-exp-sum nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-attention-weighted-prefix-is-bounded-by-probability-mass
  (let ((sum (fq468-attention-weighted-value-prefix count terms values))
        (mass (fq468-attention-probability-mass count terms)))
    (implies (and (natp count) (<= count (len terms)) (<= (len terms) 2048)
                  (fq468-attention-exp-terms-legal terms) (fq468-attention-aligned-values-legal values))
             (and (<= (* -32767 mass) sum) (<= sum (* 32767 mass)))))
  :hints (("Goal" :induct (fq468-attention-weighted-value-prefix count terms values)
           :in-theory (disable fq468-attention-probability-at fq468-attention-aligned-values-legal
                               fq468-attention-exp-terms-legal nth))
          ("Subgoal *1/2"
           :use ((:instance fq468-attention-position-probability-is-nonnegative (index (1- count)))
                 (:instance fq468-attention-aligned-lane-is-legal (index (1- count)))
                 (:instance fq468-attention-multiplying-by-a-nonnegative-factor-preserves-an-upper-bound
                            (a -32767) (b (ifix (nth (1- count) values)))
                            (scale (fq468-attention-probability-at (1- count) terms)))
                 (:instance fq468-attention-multiplying-by-a-nonnegative-factor-preserves-an-upper-bound
                            (a (ifix (nth (1- count) values))) (b 32767)
                            (scale (fq468-attention-probability-at (1- count) terms))))))
  :rule-classes nil))

(defthm fq468-attention-weighted-value-prefix-fits-without-modular-wrap
  (let ((sum (fq468-attention-weighted-value-prefix count terms values)))
    (implies (and (natp count) (posp (len terms)) (<= count (len terms)) (<= (len terms) 2048)
                  (fq468-attention-exp-terms-legal terms) (fq468-attention-aligned-values-legal values))
             (and (signed-byte-p 38 sum)
                  (<= (- (* 33791 32767)) sum)
                  (<= sum (* 33791 32767)))))
  :hints (("Goal"
           :use (fq468-attention-rounded-probability-prefix-mass-is-at-most-33791
                 fq468-attention-weighted-prefix-is-bounded-by-probability-mass)
           :in-theory (e/d (unsigned-byte-p signed-byte-p acl2::integer-range-p fq468-attention-probability-at
                            fq468-attention-probability)
                           (fq468-attention-probability-mass fq468-attention-exp-terms-legal round))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-attention-pv-word (width lane group)
  (loghead width (logtail (* width lane) group)))

(defund fq468-attention-pv-cell (address lane-ram k outs)
  (logext 38 (4vec-part-select (* 38 (- 31 address)) 38
                             (fq468-attention-pin 'memory lane-ram k outs))))

(defund fq468-attention-pv-writes-cell (address ram k outs)
  (and (equal (fq468-attention-pin 'do-write ram k outs) 1)
       (equal (fq468-attention-pin 'write-address ram k outs) address)))

(defund fq468-attention-pv-cell-clock (address lane lane-ram ram k outs)
  (equal (fq468-attention-pv-cell address lane-ram (+ 2 k) outs)
         (if (fq468-attention-pv-writes-cell address ram k outs)
             (logext 38 (fq468-attention-pv-word 38 lane (fq468-attention-pin 'write-data ram k outs)))
           (fq468-attention-pv-cell address lane-ram k outs))))

(defthm fq468-attention-pv-physical-zero-write-initializes-the-watched-lane
  (implies (and (fq468-attention-pv-writes-cell address ram k outs)
                (equal (fq468-attention-pin 'phase attention k outs) 12)
                (equal (fq468-attention-pin 'write-data ram k outs) 0)
                (fq468-attention-pv-cell-clock address lane lane-ram ram k outs))
           (equal (fq468-attention-pv-cell address lane-ram (+ 2 k) outs) 0))
  :hints (("Goal" :in-theory (enable fq468-attention-pv-cell-clock fq468-attention-pv-word)))
  :rule-classes nil)

; Once initialized by VALUE_ZERO, this watched address can only take an
; owned state-24 product for its next context position. Writes to other
; groups leave the cell and its position rank unchanged.
(defund fq468-attention-pv-clock (rank address lane terms values attention lane-ram ram k outs)
  (let* ((take (fq468-attention-pv-writes-cell address ram k outs))
         (prior (logext 38 (fq468-attention-pv-word 38 lane (fq468-attention-pin 'read-data ram k outs))))
         (probability (fq468-attention-signed-pin 16 'workspace-probability attention k outs))
         (value (logext 16 (fq468-attention-pv-word 16 lane (fq468-attention-pin 'aligned-group attention k outs))))
         (product (fq468-attention-signed-pin 32 'value-product lane-ram k outs)))
    (and (fq468-attention-pv-cell-clock address lane lane-ram ram k outs)
         (implies take
                  (and (< rank (len terms))
                       (equal (fq468-attention-pin 'phase attention k outs) 24)
                       (equal (fq468-attention-pin 'interface-live attention k outs) 1)
                       (equal (fq468-attention-pin 'scan-position attention k outs) rank)
                       (equal (fq468-attention-pin 'read-valid ram k outs) 1)
                       (equal (fq468-attention-pin 'read-tag ram k outs) address)
                       (equal prior (fq468-attention-pv-cell address lane-ram k outs))
                       (equal probability (fq468-attention-probability-at rank terms))
                       (equal value (ifix (nth rank values)))
                       (equal product (* probability value))
                       (equal (fq468-attention-pv-word 38 lane (fq468-attention-pin 'write-data ram k outs))
                              (loghead 38 (+ prior product))))))))

(defun fq468-attention-pv-window (n k rank address lane terms values attention lane-ram ram outs)
  (if (zp n)
      t
    (and (fq468-attention-pv-clock rank address lane terms values attention lane-ram ram k outs)
         (fq468-attention-pv-window
          (1- n) (+ 2 k) (if (fq468-attention-pv-writes-cell address ram k outs) (+ 1 rank) rank)
          address lane terms values attention lane-ram ram outs))))

(defun fq468-attention-pv-count (n k address ram outs)
  (if (zp n)
      0
    (+ (if (fq468-attention-pv-writes-cell address ram k outs) 1 0)
       (fq468-attention-pv-count (1- n) (+ 2 k) address ram outs))))

(local (defthm fq468-attention-weighted-prefix-advances-by-the-indexed-product
  (implies (natp rank)
           (equal (fq468-attention-weighted-value-prefix (+ 1 rank) terms values)
                  (+ (fq468-attention-weighted-value-prefix rank terms values)
                     (* (fq468-attention-probability-at rank terms) (ifix (nth rank values))))))
  :hints (("Goal"
           :expand ((fq468-attention-weighted-value-prefix (+ 1 rank) terms values))
           :in-theory (disable fq468-attention-weighted-value-prefix nth)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-attention-pv-clock-extends-the-mathematical-prefix
  (let ((take (fq468-attention-pv-writes-cell address ram k outs)))
    (implies (and (natp rank) (<= rank (len terms)) (posp (len terms)) (<= (len terms) 2048)
                  (fq468-attention-exp-terms-legal terms) (fq468-attention-aligned-values-legal values)
                  (equal (fq468-attention-pv-cell address lane-ram k outs)
                         (fq468-attention-weighted-value-prefix rank terms values))
                  (fq468-attention-pv-clock rank address lane terms values attention lane-ram ram k outs))
             (and (<= (+ rank (if take 1 0)) (len terms))
                  (equal (fq468-attention-pv-cell address lane-ram (+ 2 k) outs)
                         (fq468-attention-weighted-value-prefix (+ rank (if take 1 0)) terms values)))))
  :hints (("Goal"
           :use (fq468-attention-weighted-prefix-advances-by-the-indexed-product
                 (:instance fq468-attention-weighted-value-prefix-fits-without-modular-wrap (count (+ 1 rank))))
           :in-theory (e/d (fq468-attention-pv-clock fq468-attention-pv-cell-clock acl2::logext-identity)
                           (fq468-attention-weighted-value-prefix fq468-attention-exp-terms-legal
                            fq468-attention-aligned-values-legal fq468-attention-probability-at
                            fq468-attention-pv-writes-cell logext loghead nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-attention-pv-cell-is-the-ordered-signed-weighted-value-prefix
  (implies (and (natp n) (natp k) (natp rank) (<= rank (len terms)) (posp (len terms)) (<= (len terms) 2048)
                (fq468-attention-exp-terms-legal terms) (fq468-attention-aligned-values-legal values)
                (equal (fq468-attention-pv-cell address lane-ram k outs)
                       (fq468-attention-weighted-value-prefix rank terms values))
                (fq468-attention-pv-window n k rank address lane terms values attention lane-ram ram outs))
           (and (<= (+ rank (fq468-attention-pv-count n k address ram outs)) (len terms))
                (equal (fq468-attention-pv-cell address lane-ram (+ k (* 2 n)) outs)
                       (fq468-attention-weighted-value-prefix
                        (+ rank (fq468-attention-pv-count n k address ram outs)) terms values))))
  :hints (("Goal"
           :induct (fq468-attention-pv-window n k rank address lane terms values attention lane-ram ram outs)
           :in-theory (disable fq468-attention-pv-clock fq468-attention-pv-writes-cell
                               fq468-attention-weighted-value-prefix fq468-attention-exp-terms-legal
                               fq468-attention-aligned-values-legal))
          ("Subgoal *1/2" :use (fq468-attention-pv-clock-extends-the-mathematical-prefix)))
  :rule-classes nil)

(defund fq468-attention-pv-divider-request-clock (address lane attention ram divider k outs)
  (and (equal (fq468-attention-pin 'phase attention k outs) 15)
       (equal (fq468-attention-pin 'read-valid ram k outs) 1)
       (equal (fq468-attention-pin 'read-tag ram k outs) address)
       (equal (fq468-attention-pin 'coordinate-lane attention k outs) lane)
       (equal (fq468-attention-pin 'request-valid divider k outs) 1)
       (equal (fq468-attention-pin 'request-ready divider k outs) 1)
       (equal (fq468-attention-signed-pin 64 'numerator divider k outs)
              (logext 38 (fq468-attention-pv-word 38 lane (fq468-attention-pin 'read-data ram k outs))))
       (equal (fq468-attention-pin 'divisor divider k outs) 32767)))

(defthm fq468-attention-value-divider-takes-the-complete-ordered-pv-sum
  (let* ((start (+ 2 k)) (end (+ start (* 2 n))))
    (implies (and (natp n) (natp k) (posp (len terms)) (<= (len terms) 2048)
                  (fq468-attention-exp-terms-legal terms) (fq468-attention-aligned-values-legal values)
                  (fq468-attention-pv-writes-cell address ram k outs)
                  (equal (fq468-attention-pin 'phase attention k outs) 12)
                  (equal (fq468-attention-pin 'write-data ram k outs) 0)
                  (fq468-attention-pv-cell-clock address lane lane-ram ram k outs)
                  (fq468-attention-pv-window n start 0 address lane terms values attention lane-ram ram outs)
                  (equal (fq468-attention-pv-count n start address ram outs) (len terms))
                  (fq468-attention-pv-divider-request-clock address lane attention ram divider end outs)
                  (equal (logext 38 (fq468-attention-pv-word 38 lane (fq468-attention-pin 'read-data ram end outs)))
                         (fq468-attention-pv-cell address lane-ram end outs)))
             (and (equal (fq468-attention-signed-pin 64 'numerator divider end outs)
                         (fq468-attention-weighted-value-prefix (len terms) terms values))
                  (equal (fq468-attention-pin 'divisor divider end outs) 32767))))
  :hints (("Goal"
           :use (fq468-attention-pv-physical-zero-write-initializes-the-watched-lane
                 (:instance fq468-attention-pv-cell-is-the-ordered-signed-weighted-value-prefix
                            (k (+ 2 k)) (rank 0)))
           :expand ((fq468-attention-weighted-value-prefix 0 terms values))
           :in-theory (e/d (fq468-attention-pv-divider-request-clock)
                           (fq468-attention-weighted-value-prefix fq468-attention-pv-window
                            fq468-attention-pv-count fq468-attention-pv-cell-clock logext))
           :do-not-induct t))
  :rule-classes nil)
