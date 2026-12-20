(in-package "SV")

(include-book "kv-stage-memory-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-reference-word-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; List order is the physical generate-lane index. Each lane contributes
; its key (bits 15:0) or value (bits 31:16), with lane zero in the low bits.
(defun fq468-kv-write-observed-lanes (lane-maps address value-p k outs)
  (if (endp lane-maps)
      0
    (let ((pair (fq468-kv-stage-memory-cell (car lane-maps) address k outs)))
      (logapp 16 (if value-p (logtail 16 pair) pair)
              (fq468-kv-write-observed-lanes (cdr lane-maps) address value-p k outs)))))

(defund fq468-kv-write-data-route (cache lane-maps k outs)
  (let* ((head (fq468-projection-tile-pin 'write-head cache k outs))
         (word (fq468-projection-tile-pin 'write-word cache k outs))
         (key-exponents (fq468-projection-tile-pin 'pending-key-exponents cache k outs))
         (value-exponents (fq468-projection-tile-pin 'pending-value-exponents cache k outs))
         (address (fq468-kv-write-data-address head word)))
    (and (unsigned-byte-p 1 head) (natp word) (< word 9)
         (equal (len lane-maps) 16)
         (equal (fq468-projection-tile-pin 'write-data cache k outs)
                (if (< word 8)
                    (fq468-kv-write-observed-lanes lane-maps address (<= 4 word) k outs)
                  (logapp 8 (logtail (* 8 head) key-exponents)
                          (loghead 8 (logtail (* 8 head) value-exponents))))))))

; CAPTURE is (first-clock clocks datapath key-source value-source).
; The witness uses the same watched coordinate in the capture window
; and in the interval to the particular serialized write.
(defun fq468-kv-write-retained-lanes (lane-maps lane address capture cache k outs)
  (if (endp lane-maps)
      t
    (let* ((start (first capture)) (clocks (second capture))
           (end (+ start (* 2 clocks)))
           (gap (/ (- k end) 2))
           (coordinate (logapp 4 lane address))
           (lane-map (car lane-maps)))
      (and (natp gap)
           (unsigned-byte-p 7 coordinate)
           (fq468-kv-stage-memory-window clocks start lane-map coordinate cache outs)
           (fq468-kv-stage-memory-window gap end lane-map coordinate cache outs)
           (equal (fq468-kv-stage-accepted-pairs gap end cache outs) nil)
           (fq468-kv-write-retained-lanes (cdr lane-maps) (+ 1 lane) address capture cache k outs)))))

(defund fq468-kv-write-completed-capture (capture cache outs)
  (let* ((start (first capture)) (clocks (second capture)) (datapath (third capture))
         (key-source (fourth capture)) (value-source (fifth capture))
         (end (+ start (* 2 clocks))))
    (and (natp start) (natp clocks)
         (equal (fq468-projection-tile-pin 'pair-pending datapath start outs) 0)
         (equal (fq468-projection-tile-pin 'input-done datapath start outs) 0)
         (equal (fq468-projection-tile-pin 'input-index datapath start outs) 0)
         (fq468-kv-stage-retained-window clocks start datapath cache key-source value-source outs)
         (equal (fq468-projection-tile-pin 'input-done datapath end outs) 1))))

(local (defthm fq468-kv-write-cell-holds-the-completed-pair
  (let* ((coordinate (logapp 4 lane address))
         (key-source (fourth capture)) (value-source (fifth capture)))
    (implies (and (natp k) (natp address) (consp lane-maps)
                  (fq468-kv-write-completed-capture capture cache outs)
                  (fq468-kv-write-retained-lanes lane-maps lane address capture cache k outs))
             (equal (fq468-kv-stage-memory-cell (car lane-maps) address k outs)
                    (fq468-kv-stage-packed-pair (nth coordinate (fifth key-source))
                                               (nth coordinate (fifth value-source))))))
  :hints (("Goal"
           :use ((:instance fq468-kv-stage-completed-cell-comes-from-both-normalized-frames
                            (n (second capture)) (k (first capture))
                            (coordinate (logapp 4 lane address)) (lane-map (car lane-maps))
                            (datapath (third capture)) (key-source (fourth capture)) (value-source (fifth capture)))
                 (:instance fq468-kv-stage-memory-keeps-its-cell-while-no-pairs-are-captured
                            (n (/ (- k (+ (first capture) (* 2 (second capture)))) 2))
                            (k (+ (first capture) (* 2 (second capture))))
                            (coordinate (logapp 4 lane address)) (lane-map (car lane-maps))))
           :expand ((fq468-kv-write-retained-lanes lane-maps lane address capture cache k outs))
           :in-theory (e/d (fq468-kv-write-completed-capture)
                           (fq468-kv-stage-retained-window fq468-kv-stage-memory-window fq468-kv-stage-accepted-pairs
                            fq468-kv-stage-packed-pair logapp logtail nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-kv-write-observed-lanes-are-the-reference-lanes
  (let ((values (fifth (if value-p (fifth capture) (fourth capture)))))
    (implies (and (natp k) (natp address)
                  (fq468-kv-write-completed-capture capture cache outs)
                  (fq468-kv-write-retained-lanes lane-maps lane address capture cache k outs))
             (equal (fq468-kv-write-observed-lanes lane-maps address value-p k outs)
                    (fq468-kv-write-reference-lanes (len lane-maps) lane address values))))
  :hints (("Goal"
           :induct (fq468-kv-write-retained-lanes lane-maps lane address capture cache k outs)
           :in-theory (e/d (fq468-kv-stage-packed-pair)
                           (fq468-kv-write-completed-capture fq468-kv-stage-memory-window
                            fq468-kv-stage-accepted-pairs logtail logapp loghead nth)))
          ("Subgoal *1/2" :use (fq468-kv-write-cell-holds-the-completed-pair)))
  :rule-classes nil))

(defthm fq468-kv-write-data-comes-from-held-normalized-frames-and-exponents
  (let* ((head (fq468-projection-tile-pin 'write-head cache k outs))
         (word (fq468-projection-tile-pin 'write-word cache k outs))
         (key-source (fourth capture))
         (value-source (fifth capture))
         (key-exponents (logapp 8 (sixth key-source) (loghead 8 (sixth key-source))))
         (value-exponents (logapp 8 (sixth value-source) (loghead 8 (sixth value-source)))))
    (implies (and (natp k) (fq468-kv-write-completed-capture capture cache outs)
                  (fq468-kv-write-data-route cache lane-maps k outs)
                  (if (< word 8)
                      (fq468-kv-write-retained-lanes
                       lane-maps 0 (fq468-kv-write-data-address head word) capture cache k outs)
                    (and (equal (fq468-projection-tile-pin 'pending-key-exponents cache k outs) key-exponents)
                         (equal (fq468-projection-tile-pin 'pending-value-exponents cache k outs) value-exponents))))
             (equal (fq468-projection-tile-pin 'write-data cache k outs)
                    (fq468-kv-write-reference-data head word (fifth key-source) (fifth value-source)
                                                   key-exponents value-exponents))))
  :hints (("Goal"
           :use ((:instance fq468-kv-write-observed-lanes-are-the-reference-lanes
                            (lane 0)
                            (address (fq468-kv-write-data-address
                                      (fq468-projection-tile-pin 'write-head cache k outs)
                                      (fq468-projection-tile-pin 'write-word cache k outs)))
                            (value-p (<= 4 (fq468-projection-tile-pin 'write-word cache k outs)))))
           :in-theory (e/d (fq468-kv-write-data-route fq468-kv-write-reference-data fq468-kv-write-data-address)
                           (fq468-kv-write-observed-lanes fq468-kv-write-reference-lanes fq468-kv-write-completed-capture
                            fq468-kv-write-retained-lanes logtail logapp loghead nth))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-write-word-history (n k cache outs)
  (if (zp n)
      nil
    (let ((remaining (fq468-kv-write-word-history (1- n) (+ 2 k) cache outs)))
      (if (fq468-kv-write-request-taken cache k outs)
          (cons (append (fq468-kv-write-descriptor cache k outs)
                        (list (fq468-projection-tile-pin 'write-data cache k outs)))
                remaining)
        remaining))))

(defun fq468-kv-write-reference-words (descriptors key-source value-source)
  (if (endp descriptors)
      nil
    (let* ((descriptor (car descriptors))
           (key-exp (sixth key-source))
           (value-exp (sixth value-source)))
      (cons (append descriptor
                    (list (fq468-kv-write-reference-data
                           (third descriptor) (fourth descriptor) (fifth key-source) (fifth value-source)
                           (logapp 8 key-exp (loghead 8 key-exp)) (logapp 8 value-exp (loghead 8 value-exp)))))
            (fq468-kv-write-reference-words (cdr descriptors) key-source value-source)))))

(defun fq468-kv-write-data-window (n k cache lane-maps capture outs)
  (if (zp n)
      t
    (let ((head (fq468-projection-tile-pin 'write-head cache k outs))
          (word (fq468-projection-tile-pin 'write-word cache k outs))
          (key-exp (sixth (fourth capture)))
          (value-exp (sixth (fifth capture))))
      (and (implies (fq468-kv-write-request-taken cache k outs)
                    (and (fq468-kv-write-data-route cache lane-maps k outs)
                         (if (< word 8)
                             (fq468-kv-write-retained-lanes
                              lane-maps 0 (fq468-kv-write-data-address head word) capture cache k outs)
                           (and (equal (fq468-projection-tile-pin 'pending-key-exponents cache k outs)
                                       (logapp 8 key-exp (loghead 8 key-exp)))
                                (equal (fq468-projection-tile-pin 'pending-value-exponents cache k outs)
                                       (logapp 8 value-exp (loghead 8 value-exp)))))))
           (fq468-kv-write-data-window (1- n) (+ 2 k) cache lane-maps capture outs)))))

(defthm fq468-kv-write-accepted-payloads-extend-the-ordered-descriptors
  (implies (and (natp n) (natp k)
                (fq468-kv-write-completed-capture capture cache outs)
                (fq468-kv-write-data-window n k cache lane-maps capture outs))
           (equal (fq468-kv-write-word-history n k cache outs)
                  (fq468-kv-write-reference-words (fq468-kv-write-request-history n k cache outs)
                                                   (fourth capture) (fifth capture))))
  :hints (("Goal"
           :induct (fq468-kv-write-data-window n k cache lane-maps capture outs)
           :in-theory (disable fq468-kv-write-completed-capture fq468-kv-write-data-route fq468-kv-write-retained-lanes
                               fq468-kv-write-data-address fq468-kv-write-reference-data logapp loghead))
          ("Subgoal *1/2"
           :use (fq468-kv-write-data-comes-from-held-normalized-frames-and-exponents)
           :in-theory (e/d (fq468-kv-write-descriptor)
                           (fq468-kv-write-completed-capture fq468-kv-write-data-route fq468-kv-write-retained-lanes
                            fq468-kv-write-data-address fq468-kv-write-reference-data logapp loghead))))
  :rule-classes nil)

(defthm fq468-kv-persisted-window-delivers-all-eighteen-reference-words
  (let ((end (+ k (* 2 n))))
    (implies (and (natp n) (natp k)
                  (fq468-kv-write-completed-capture capture cache outs)
                  (fq468-kv-write-data-window n k cache lane-maps capture outs)
                  (equal (fq468-projection-tile-pin 'state cache k outs) 2)
                  (equal (fq468-projection-tile-pin 'head cache k outs) 0)
                  (equal (fq468-projection-tile-pin 'word cache k outs) 0)
                  (fq468-kv-write-window n k layer position cache outs)
                  (equal (fq468-projection-tile-pin 'state cache end outs) 4))
             (and (equal (fq468-kv-write-word-history n k cache outs)
                         (fq468-kv-write-reference-words (fq468-kv-write-reference-history 18 0 layer position)
                                                         (fourth capture) (fifth capture)))
                  (equal (fq468-kv-write-completion-count n k cache outs) 18)
                  (equal (fq468-projection-tile-pin 'prefixes cache end outs)
                         (fq468-projection-tile-pin 'prefixes cache k outs)))))
  :hints (("Goal"
           :use (fq468-kv-write-pending-contains-two-completed-head-rows-before-commit
                 fq468-kv-write-accepted-payloads-extend-the-ordered-descriptors)
           :in-theory (disable fq468-kv-write-window fq468-kv-write-data-window fq468-kv-write-completed-capture
                               fq468-kv-write-word-history fq468-kv-write-request-history fq468-kv-write-completion-count
                               fq468-kv-write-reference-words fq468-kv-write-reference-history)
           :do-not-induct t))
  :rule-classes nil)
