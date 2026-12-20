(in-package "SV")

(include-book "attention-cache-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-attention-score-lane (lane vector)
  (logext 16 (logtail (* 16 lane) vector)))

(defun fq468-attention-score-lanes-legal (count vector)
  (if (zp count)
      t
    (and (not (equal (fq468-attention-score-lane (1- count) vector) -32768))
         (fq468-attention-score-lanes-legal (1- count) vector))))

(defun fq468-attention-score-lane-dot (count query key)
  (if (zp count)
      0
    (+ (* (fq468-attention-score-lane (1- count) query)
          (fq468-attention-score-lane (1- count) key))
       (fq468-attention-score-lane-dot (1- count) query key))))

(defund fq468-attention-score-group-dot (group query key)
  (fq468-attention-score-lane-dot 8 (fq468-attention-group group query) (fq468-attention-group group key)))

(defun fq468-attention-score-prefix-dot (groups query key)
  (if (zp groups)
      0
    (+ (fq468-attention-score-prefix-dot (1- groups) query key)
       (fq468-attention-score-group-dot (1- groups) query key))))

(defun fq468-attention-score-groups-legal (groups vector)
  (if (zp groups)
      t
    (and (fq468-attention-score-lanes-legal 8 (fq468-attention-group (1- groups) vector))
         (fq468-attention-score-groups-legal (1- groups) vector))))

(local (defthm fq468-attention-i16-product-bounds
  (implies (and (integerp a) (integerp b) (<= -32767 a) (<= a 32767) (<= -32767 b) (<= b 32767))
           (and (<= -1073676289 (* a b)) (<= (* a b) 1073676289)))
  :hints (("Goal" :cases ((< a 0) (< b 0)) :nonlinearp t :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-attention-symmetric-lanes-bound-one-product
  (let ((a (fq468-attention-score-lane lane query))
        (b (fq468-attention-score-lane lane key)))
    (implies (and (not (equal a -32768)) (not (equal b -32768)))
             (and (<= -1073676289 (* a b)) (<= (* a b) 1073676289))))
  :hints (("Goal"
           :use ((:instance fq468-attention-i16-product-bounds
                            (a (fq468-attention-score-lane lane query))
                            (b (fq468-attention-score-lane lane key)))
                 (:instance bitops::signed-byte-p-of-logext
                            (acl2::size1 16) (acl2::size 16) (acl2::i (logtail (* 16 lane) query)))
                 (:instance bitops::signed-byte-p-of-logext
                            (acl2::size1 16) (acl2::size 16) (acl2::i (logtail (* 16 lane) key))))
           :in-theory (e/d (fq468-attention-score-lane signed-byte-p acl2::integer-range-p)
                           (bitops::signed-byte-p-of-logext))
           :nonlinearp t :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-attention-lane-dot-bounds
  (implies (and (natp count)
                (fq468-attention-score-lanes-legal count query)
                (fq468-attention-score-lanes-legal count key))
           (and (<= (* -1073676289 count) (fq468-attention-score-lane-dot count query key))
                (<= (fq468-attention-score-lane-dot count query key) (* 1073676289 count))))
  :hints (("Goal" :induct (fq468-attention-score-lane-dot count query key)
           :in-theory (disable fq468-attention-score-lane))
          ("Subgoal *1/2" :use ((:instance fq468-attention-symmetric-lanes-bound-one-product
                                           (lane (1- count))))))
  :rule-classes nil))

(local (defthm fq468-attention-score-prefix-dot-bounds
  (implies (and (natp groups)
                (fq468-attention-score-groups-legal groups query)
                (fq468-attention-score-groups-legal groups key))
           (and (<= (* -8589410312 groups) (fq468-attention-score-prefix-dot groups query key))
                (<= (fq468-attention-score-prefix-dot groups query key) (* 8589410312 groups))))
  :hints (("Goal" :induct (fq468-attention-score-prefix-dot groups query key)
           :in-theory (disable fq468-attention-score-group-dot fq468-attention-group))
          ("Subgoal *1/2"
           :use ((:instance fq468-attention-lane-dot-bounds
                            (count 8) (query (fq468-attention-group (1- groups) query))
                            (key (fq468-attention-group (1- groups) key))))
           :in-theory (e/d (fq468-attention-score-group-dot)
                           (fq468-attention-group fq468-attention-score-lane-dot fq468-attention-score-lanes-legal))))
  :rule-classes nil))

(defthm fq468-attention-score-prefix-dot-fits-the-raw-score-width
  (implies (and (natp groups) (<= groups 8)
                (fq468-attention-score-groups-legal groups query)
                (fq468-attention-score-groups-legal groups key))
           (and (<= -68719476735 (fq468-attention-score-prefix-dot groups query key))
                (<= (fq468-attention-score-prefix-dot groups query key) 68719476735)))
  :hints (("Goal"
           :use ((:instance fq468-attention-score-prefix-dot-bounds))
           :in-theory (disable fq468-attention-score-prefix-dot fq468-attention-score-groups-legal)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-attention-score-lane-dot-is-integer
  (integerp (fq468-attention-score-lane-dot count query key))
  :hints (("Goal" :in-theory (enable fq468-attention-score-lane)))
  :rule-classes :type-prescription))

(local (defthm fq468-attention-score-prefix-is-integer
  (integerp (fq468-attention-score-prefix-dot groups query key))
  :hints (("Goal" :in-theory (enable fq468-attention-score-group-dot)))
  :rule-classes :type-prescription))

(local (defthm fq468-attention-shorter-group-prefix-is-legal
  (implies (and (natp prefix) (natp groups) (<= prefix groups)
                (fq468-attention-score-groups-legal groups vector))
           (fq468-attention-score-groups-legal prefix vector))
  :hints (("Goal" :induct (fq468-attention-score-groups-legal groups vector)
           :in-theory (disable fq468-attention-score-lanes-legal)))
  :rule-classes nil))

(defund fq468-attention-score-accumulator (attention k outs)
  (fq468-attention-signed-pin 38 'score-accumulator attention k outs))

(defund fq468-attention-score-raw-record (workspace k outs)
  (list (fq468-attention-pin 'write-address workspace k outs)
        (fq468-attention-pin 'bank0-write workspace k outs)
        (fq468-attention-pin 'bank1-write workspace k outs)
        (fq468-attention-pin 'bank2-write workspace k outs)))

(defund fq468-attention-score-reference-record (head position score exponent)
  (list (+ (* 2048 head) position)
        (loghead 18 score)
        (loghead 18 (logtail 18 score))
        (logapp 1 (logtail 36 score) (loghead 8 exponent))))

; Each healthy ST_SCORE_QUERY_USE consumes one group. Before the terminal
; group only the accumulator is updated. The terminal group writes the
; 37-bit dot and signed exponent to the real three-bank workspace.
(defund fq468-attention-score-clock (group head position query key exponent attention workspace k outs)
  (let* ((terminal (equal group 7))
         (sum (fq468-attention-signed-pin 39 'next-score-sum attention k outs))
         (score-exp (fq468-attention-signed-pin 8 'pending-score-exponent attention k outs))
         (fit (and (<= -68719476735 sum) (<= sum 68719476735))))
    (and (natp group) (< group 8)
         (unsigned-byte-p 2 head) (unsigned-byte-p 11 position)
         (equal (fq468-attention-pin 'phase attention k outs) 33)
         (equal (fq468-attention-pin 'interface-live attention k outs) 1)
         (equal (fq468-attention-pin 'coordinate attention k outs) (* 8 group))
         (equal (fq468-attention-pin 'head attention k outs) head)
         (equal (fq468-attention-pin 'scan-position attention k outs) position)
         (equal (fq468-attention-pin 'query-group attention k outs) (fq468-attention-group group query))
         (equal (fq468-attention-pin 'score-key-group attention k outs) (fq468-attention-group group key))
         (equal (fq468-attention-signed-pin 39 'score-group-sum attention k outs)
                (fq468-attention-score-lane-dot 8 (fq468-attention-pin 'query-group attention k outs)
                                                 (fq468-attention-pin 'score-key-group attention k outs)))
         (equal sum (logext 39 (+ (fq468-attention-score-accumulator attention k outs)
                                  (fq468-attention-signed-pin 39 'score-group-sum attention k outs))))
         (equal score-exp exponent)
         (implies (not terminal)
                  (equal (fq468-attention-score-accumulator attention (+ 2 k) outs) (logext 38 sum)))
         (equal (fq468-attention-pin 'write workspace k outs) (if (and terminal fit) 1 0))
         (implies (and terminal fit)
                  (and (equal (fq468-attention-pin 'write-address workspace k outs) (logapp 11 position head))
                       (equal (fq468-attention-pin 'bank0-write workspace k outs) (loghead 18 sum))
                       (equal (fq468-attention-pin 'bank1-write workspace k outs) (loghead 18 (logtail 18 sum)))
                       (equal (fq468-attention-pin 'bank2-write workspace k outs)
                              (logapp 1 (logtail 36 sum) (loghead 8 score-exp))))))))

(local (defthm fq468-attention-score-prefix-adds-the-next-group
  (implies (natp group)
           (equal (fq468-attention-score-prefix-dot (+ 1 group) query key)
                  (+ (fq468-attention-score-prefix-dot group query key)
                     (fq468-attention-score-group-dot group query key))))
  :hints (("Goal"
           :expand ((fq468-attention-score-prefix-dot (+ 1 group) query key))
           :in-theory (disable fq468-attention-score-prefix-dot)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-attention-score-clock-consumes-its-group-without-overflow
  (let ((total (fq468-attention-score-prefix-dot (+ 1 group) query key)))
    (implies (and (fq468-attention-score-clock group head position query key exponent attention workspace k outs)
                  (fq468-attention-score-groups-legal 8 query)
                  (fq468-attention-score-groups-legal 8 key)
                  (equal (fq468-attention-score-accumulator attention k outs)
                         (fq468-attention-score-prefix-dot group query key)))
             (and (equal (fq468-attention-signed-pin 39 'next-score-sum attention k outs) total)
                  (if (equal group 7)
                      (and (equal (fq468-attention-pin 'write workspace k outs) 1)
                           (equal (fq468-attention-score-raw-record workspace k outs)
                                  (fq468-attention-score-reference-record head position total exponent)))
                    (and (equal (fq468-attention-pin 'write workspace k outs) 0)
                         (equal (fq468-attention-score-accumulator attention (+ 2 k) outs) total))))))
  :hints (("Goal"
           :use (fq468-attention-score-prefix-adds-the-next-group
                 (:instance fq468-attention-shorter-group-prefix-is-legal
                            (prefix (+ 1 group)) (groups 8) (vector query))
                 (:instance fq468-attention-shorter-group-prefix-is-legal
                            (prefix (+ 1 group)) (groups 8) (vector key))
                 (:instance fq468-attention-score-prefix-dot-fits-the-raw-score-width (groups (+ 1 group))))
           :in-theory (e/d (fq468-attention-score-clock fq468-attention-score-group-dot
                            fq468-attention-score-raw-record fq468-attention-score-reference-record
                            logapp acl2::logext-identity acl2::loghead-identity)
                           (fq468-attention-group fq468-attention-score-lane-dot
                            fq468-attention-score-prefix-dot fq468-attention-score-groups-legal loghead logtail logext))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-attention-score-clock-window (n k group head position query key exponent attention workspace outs)
  (if (zp n)
      t
    (and (fq468-attention-score-clock group head position query key exponent attention workspace k outs)
         (fq468-attention-score-clock-window (1- n) (+ 2 k) (+ 1 group) head position query key
                                            exponent attention workspace outs))))

(defthm fq468-attention-score-partial-fold-follows-every-early-group
  (implies (and (natp n) (natp k) (natp group) (<= (+ group n) 7)
                (fq468-attention-score-groups-legal 8 query)
                (fq468-attention-score-groups-legal 8 key)
                (equal (fq468-attention-score-accumulator attention k outs)
                       (fq468-attention-score-prefix-dot group query key))
                (fq468-attention-score-clock-window n k group head position query key exponent attention workspace outs))
           (equal (fq468-attention-score-accumulator attention (+ k (* 2 n)) outs)
                  (fq468-attention-score-prefix-dot (+ group n) query key)))
  :hints (("Goal"
           :induct (fq468-attention-score-clock-window n k group head position query key exponent attention workspace outs)
           :in-theory (disable fq468-attention-score-accumulator fq468-attention-score-prefix-dot
                               fq468-attention-score-clock fq468-attention-score-groups-legal))
          ("Subgoal *1/2" :use (fq468-attention-score-clock-consumes-its-group-without-overflow)))
  :rule-classes nil)

(defthm fq468-attention-terminal-score-write-is-the-exact-sixty-four-lane-dot
  (let ((last (+ 14 k)))
    (implies (and (natp k)
                  (fq468-attention-score-groups-legal 8 query)
                  (fq468-attention-score-groups-legal 8 key)
                  (equal (fq468-attention-score-accumulator attention k outs) 0)
                  (fq468-attention-score-clock-window 7 k 0 head position query key exponent attention workspace outs)
                  (fq468-attention-score-clock 7 head position query key exponent attention workspace last outs))
             (and (equal (fq468-attention-pin 'write workspace last outs) 1)
                  (equal (fq468-attention-score-raw-record workspace last outs)
                         (fq468-attention-score-reference-record
                          head position (fq468-attention-score-prefix-dot 8 query key) exponent)))))
  :hints (("Goal"
           :use ((:instance fq468-attention-score-partial-fold-follows-every-early-group (n 7) (group 0))
                 (:instance fq468-attention-score-clock-consumes-its-group-without-overflow (k (+ 14 k)) (group 7)))
           :expand ((fq468-attention-score-prefix-dot 0 query key))
           :in-theory (disable fq468-attention-score-accumulator fq468-attention-score-clock fq468-attention-score-clock-window
                               fq468-attention-score-prefix-dot fq468-attention-score-groups-legal
                               fq468-attention-score-raw-record fq468-attention-score-reference-record)
           :do-not-induct t))
  :rule-classes nil)
