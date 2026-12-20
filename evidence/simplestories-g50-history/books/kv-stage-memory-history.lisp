(in-package "SV")

(include-book "kv-stage-retained-sources" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-kv-stage-memory-cell (lane-map address k outs)
  (4vec-part-select (* 32 (- 7 address)) 32
                    (fq468-projection-tile-pin 'memory lane-map k outs)))

(defund fq468-kv-stage-packed-pair (key value)
  (logapp 16 key (loghead 16 value)))

; Each lane has eight storage addresses. An accepted coordinate selects
; its lane in bits 3:0 and its address in bits 6:4. Other cells hold.
(defund fq468-kv-stage-memory-clock (lane-map coordinate cache k outs)
  (let* ((next (+ 2 k))
         (address (logtail 4 coordinate))
         (take (fq468-kv-stage-takes-pair cache k outs))
         (current (fq468-kv-stage-memory-cell lane-map address k outs)))
    (and (equal (fq468-projection-tile-pin 'memory-write cache k outs) (if take 1 0))
         (implies take
                  (equal (fq468-projection-tile-pin 'expected-coordinate cache k outs)
                         (fq468-projection-tile-pin 'coordinate cache k outs)))
         (equal (fq468-kv-stage-memory-cell lane-map address next outs)
                (if (and take (equal (fq468-projection-tile-pin 'expected-coordinate cache k outs) coordinate))
                    (fq468-kv-stage-packed-pair
                     (logext 16 (fq468-projection-tile-pin 'key cache k outs))
                     (logext 16 (fq468-projection-tile-pin 'value cache k outs)))
                  current)))))

(defun fq468-kv-stage-memory-window (n k lane-map coordinate cache outs)
  (if (zp n)
      t
    (and (fq468-kv-stage-memory-clock lane-map coordinate cache k outs)
         (fq468-kv-stage-memory-window (1- n) (+ 2 k) lane-map coordinate cache outs))))

(defun fq468-kv-stage-memory-fold (pairs coordinate cell)
  (if (endp pairs)
      cell
    (let ((pair (car pairs)))
      (fq468-kv-stage-memory-fold (cdr pairs) coordinate
                                  (if (equal (first pair) coordinate)
                                      (fq468-kv-stage-packed-pair (second pair) (third pair))
                                    cell)))))

(defthm fq468-kv-stage-cell-follows-its-accepted-coordinate-history
  (let* ((end (+ k (* 2 n)))
         (address (logtail 4 coordinate))
         (cell (fq468-kv-stage-memory-cell lane-map address k outs))
         (pairs (fq468-kv-stage-accepted-pairs n k cache outs)))
    (implies (and (natp n) (natp k)
                  (fq468-kv-stage-memory-window n k lane-map coordinate cache outs))
             (equal (fq468-kv-stage-memory-cell lane-map address end outs)
                    (fq468-kv-stage-memory-fold pairs coordinate cell))))
  :hints (("Goal"
           :induct (fq468-kv-stage-memory-window n k lane-map coordinate cache outs)
           :in-theory (e/d (fq468-kv-stage-memory-clock fq468-kv-stage-pair)
                           (fq468-kv-stage-takes-pair logext logtail))))
  :rule-classes nil)

(defthm fq468-kv-stage-memory-keeps-its-cell-while-no-pairs-are-captured
  (let ((address (logtail 4 coordinate)))
    (implies (and (natp n) (natp k)
                  (fq468-kv-stage-memory-window n k lane-map coordinate cache outs)
                  (equal (fq468-kv-stage-accepted-pairs n k cache outs) nil))
             (equal (fq468-kv-stage-memory-cell lane-map address (+ k (* 2 n)) outs)
                    (fq468-kv-stage-memory-cell lane-map address k outs))))
  :hints (("Goal"
           :use (fq468-kv-stage-cell-follows-its-accepted-coordinate-history)
           :in-theory (disable fq468-kv-stage-memory-window fq468-kv-stage-accepted-pairs logtail)
           :do-not-induct t))
  :rule-classes nil)

(local (defun fq468-kv-reference-cell-induct (count row coordinate keys values cell)
  (if (zp count)
      cell
    (fq468-kv-reference-cell-induct
     (1- count) (+ 1 row) coordinate keys values
     (if (equal row coordinate)
         (fq468-kv-stage-packed-pair (nth row keys) (nth row values))
       cell)))))

(local (defthm fq468-kv-reference-cell-fold-takes-the-front-pair
  (implies (posp count)
           (equal (fq468-kv-stage-memory-fold
                   (fq468-kv-stage-reference-pairs count row keys values) coordinate cell)
                  (fq468-kv-stage-memory-fold
                   (fq468-kv-stage-reference-pairs (1- count) (+ 1 row) keys values)
                   coordinate
                   (if (equal row coordinate)
                       (fq468-kv-stage-packed-pair (nth row keys) (nth row values))
                     cell))))
  :hints (("Goal"
           :expand ((fq468-kv-stage-reference-pairs count row keys values))
           :in-theory (disable nth)
           :do-not-induct t))))

(defthm fq468-kv-reference-cell-fold-keeps-the-indexed-pair
  (implies (and (natp row) (natp coordinate) (natp count))
           (equal (fq468-kv-stage-memory-fold
                   (fq468-kv-stage-reference-pairs count row keys values) coordinate cell)
                  (if (and (<= row coordinate) (< coordinate (+ row count)))
                      (fq468-kv-stage-packed-pair (nth coordinate keys) (nth coordinate values))
                    cell)))
  :hints (("Goal"
           :induct (fq468-kv-reference-cell-induct count row coordinate keys values cell)
           :in-theory (disable nth)))
  :rule-classes nil)

(defthm fq468-kv-stage-complete-memory-has-the-retained-key-and-value
  (let ((address (logtail 4 coordinate)))
    (implies (and (natp n) (natp k) (unsigned-byte-p 7 coordinate)
                  (fq468-kv-stage-memory-window n k lane-map coordinate cache outs)
                  (equal (fq468-kv-stage-accepted-pairs n k cache outs)
                         (fq468-kv-stage-reference-pairs 128 0 keys values)))
             (equal (fq468-kv-stage-memory-cell lane-map address (+ k (* 2 n)) outs)
                    (fq468-kv-stage-packed-pair (nth coordinate keys) (nth coordinate values)))))
  :hints (("Goal"
           :use (fq468-kv-stage-cell-follows-its-accepted-coordinate-history
                 (:instance fq468-kv-reference-cell-fold-keeps-the-indexed-pair
                   (count 128) (row 0)
                   (cell (fq468-kv-stage-memory-cell lane-map (logtail 4 coordinate) k outs))))
           :in-theory (disable fq468-kv-stage-memory-fold fq468-kv-stage-reference-pairs
                               fq468-kv-stage-accepted-pairs logtail nth)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-kv-stage-completed-cell-comes-from-both-normalized-frames
  (let ((end (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (unsigned-byte-p 7 coordinate)
                  (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-index datapath k outs) 0)
                  (fq468-kv-stage-retained-window n k datapath cache key-source value-source outs)
                  (fq468-kv-stage-memory-window n k lane-map coordinate cache outs)
                  (equal (fq468-projection-tile-pin 'input-done datapath end outs) 1))
             (equal (fq468-kv-stage-memory-cell lane-map (logtail 4 coordinate) end outs)
                    (fq468-kv-stage-packed-pair (nth coordinate (fifth key-source))
                                               (nth coordinate (fifth value-source))))))
  :hints (("Goal"
           :use ((:instance fq468-kv-stage-completion-captures-both-retained-normalized-frames (writer cache))
                 (:instance fq468-kv-stage-complete-memory-has-the-retained-key-and-value
                            (keys (fifth key-source)) (values (fifth value-source))))
           :in-theory (disable fq468-kv-stage-retained-window fq468-kv-stage-memory-window
                               fq468-kv-stage-reference-pairs fq468-kv-stage-accepted-pairs nth logtail)
           :do-not-induct t))
  :rule-classes nil)
