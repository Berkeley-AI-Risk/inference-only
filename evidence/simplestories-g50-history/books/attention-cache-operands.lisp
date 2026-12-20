(in-package "SV")

(include-book "attention-value-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-attention-pin (pin map k outs)
  (fq468-projection-tile-pin pin map k outs))

(defund fq468-attention-signed-pin (width pin map k outs)
  (logext width (fq468-attention-pin pin map k outs)))

(defund fq468-attention-group (group vector)
  (loghead 128 (logtail (* 128 group) vector)))

(defund fq468-attention-held-row (attention k outs)
  (list (fq468-attention-pin 'capture-kind attention k outs)
        (fq468-attention-pin 'captured-vector attention k outs)
        (fq468-attention-signed-pin 8 'captured-value-exponent attention k outs)
        (fq468-attention-signed-pin 8 'pending-score-exponent attention k outs)))

; Bind a fault-free owned cache reply to the clock at which the consumer
; accepts it. A key reply supplies the score exponent; a value reply
; supplies the exponent later subtracted at the aligner.
(defund fq468-attention-capture-clock (kind vector exponent attention cache k outs)
  (let* ((key (equal kind 1))
         (next (+ 2 k))
         (query-exponent (fq468-attention-signed-pin 8 'query-exponent attention k outs)))
    (and (or (equal kind 1) (equal kind 2))
         (equal (fq468-attention-pin 'phase attention k outs) (if key 5 14))
         (equal (fq468-attention-pin 'response-valid cache k outs) 1)
         (equal (fq468-attention-pin 'response-ready cache k outs) 1)
         (equal (fq468-attention-pin 'response-fault cache k outs) 0)
         (equal (fq468-attention-pin 'response-kind cache k outs) kind)
         (equal (fq468-attention-pin (if key 'key-vector 'value-vector) cache k outs) vector)
         (equal (fq468-attention-signed-pin 8 (if key 'key-exponent 'value-exponent) cache k outs) exponent)
         (equal (fq468-attention-pin 'capture-kind attention next outs) kind)
         (equal (fq468-attention-pin 'captured-vector attention next outs)
                (fq468-attention-pin (if key 'key-vector 'value-vector) cache k outs))
         (if key
             (and (integerp exponent) (<= -32 exponent) (<= exponent 31)
                  (<= -32 query-exponent) (<= query-exponent 31)
                  (equal (fq468-attention-signed-pin 8 'pending-score-exponent attention next outs)
                         (logext 8 (+ query-exponent
                                      (fq468-attention-signed-pin 8 'key-exponent cache k outs) -3))))
           (equal (fq468-attention-signed-pin 8 'captured-value-exponent attention next outs)
                  (fq468-attention-signed-pin 8 'value-exponent cache k outs))))))

(defun fq468-attention-held-row-window (n k attention outs)
  (if (zp n)
      t
    (and (equal (fq468-attention-held-row attention (+ 2 k) outs)
                (fq468-attention-held-row attention k outs))
         (fq468-attention-held-row-window (1- n) (+ 2 k) attention outs))))

(local (defthm fq468-attention-holds-the-captured-row-across-consumer-stalls
  (implies (and (natp n) (natp k) (fq468-attention-held-row-window n k attention outs))
           (equal (fq468-attention-held-row attention (+ k (* 2 n)) outs)
                  (fq468-attention-held-row attention k outs)))
  :hints (("Goal" :induct (fq468-attention-held-row-window n k attention outs)))
  :rule-classes nil))

(defthm fq468-attention-cache-reply-establishes-its-value-or-score-operands
  (let ((end (+ k 2 (* 2 n))))
    (implies (and (natp k) (natp n)
                  (fq468-attention-capture-clock kind vector exponent attention cache k outs)
                  (fq468-attention-held-row-window n (+ 2 k) attention outs))
             (and (equal (fq468-attention-pin 'capture-kind attention end outs) kind)
                  (equal (fq468-attention-pin 'captured-vector attention end outs) vector)
                  (if (equal kind 1)
                      (equal (fq468-attention-signed-pin 8 'pending-score-exponent attention end outs)
                             (+ (fq468-attention-signed-pin 8 'query-exponent attention k outs) exponent -3))
                    (equal (fq468-attention-signed-pin 8 'captured-value-exponent attention end outs) exponent)))))
  :hints (("Goal"
           :use ((:instance fq468-attention-holds-the-captured-row-across-consumer-stalls (k (+ 2 k))))
           :in-theory (e/d (fq468-attention-capture-clock fq468-attention-held-row acl2::logext-identity)
                           (fq468-attention-held-row-window logext))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-attention-key-group-prefetch-preserves-the-verified-score-input
  (let ((read (+ k 2 (* 2 n))))
    (implies (and (natp k) (natp n) (unsigned-byte-p 3 group)
                  (fq468-attention-capture-clock 1 vector exponent attention cache k outs)
                  (fq468-attention-held-row-window n (+ 2 k) attention outs)
                  (equal (fq468-attention-pin 'score-prefetch attention read outs) 1)
                  (equal (fq468-attention-pin 'score-prefetch-coordinate attention read outs) (* 8 group))
                  (equal (fq468-attention-pin 'score-key-group attention (+ 2 read) outs)
                         (fq468-attention-group group (fq468-attention-pin 'captured-vector attention read outs))))
             (and (equal (fq468-attention-pin 'score-key-group attention (+ 2 read) outs)
                         (fq468-attention-group group vector))
                  (equal (fq468-attention-signed-pin 8 'pending-score-exponent attention read outs)
                         (+ (fq468-attention-signed-pin 8 'query-exponent attention k outs) exponent -3)))))
  :hints (("Goal"
           :use ((:instance fq468-attention-cache-reply-establishes-its-value-or-score-operands (kind 1)))
           :in-theory (disable fq468-attention-capture-clock fq468-attention-held-row-window
                               fq468-attention-group)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-attention-aligner-takes-the-verified-value-group-and-prefix-fit
  (let ((read (+ k 2 (* 2 n))))
    (implies (and (natp k) (natp n) (unsigned-byte-p 3 group)
                  (fq468-attention-capture-clock 2 vector exponent attention cache k outs)
                  (fq468-attention-held-row-window n (+ 2 k) attention outs)
                  (equal (fq468-attention-pin 'phase attention read outs) 23)
                  (equal (fq468-attention-pin 'coordinate attention read outs) (* 8 group))
                  (equal (fq468-attention-pin 'valid aligner read outs) 1)
                  (equal (fq468-attention-pin 'ready aligner read outs) 1)
                  (equal (fq468-attention-signed-pin 8 'value-align-exponent attention read outs)
                         (fq468-attention-fit-exponent reference-fit))
                  (equal (fq468-attention-pin 'vector aligner read outs)
                         (fq468-attention-group group (fq468-attention-pin 'captured-vector attention read outs)))
                  (equal (fq468-attention-signed-pin 9 'shift aligner read outs)
                         (- (fq468-attention-signed-pin 8 'value-align-exponent attention read outs)
                            (fq468-attention-signed-pin 8 'captured-value-exponent attention read outs))))
             (and (equal (fq468-attention-pin 'vector aligner read outs) (fq468-attention-group group vector))
                  (equal (fq468-attention-signed-pin 9 'shift aligner read outs)
                         (- (fq468-attention-fit-exponent reference-fit) exponent)))))
  :hints (("Goal"
           :use ((:instance fq468-attention-cache-reply-establishes-its-value-or-score-operands (kind 2)))
           :in-theory (disable fq468-attention-capture-clock fq468-attention-held-row-window
                               fq468-attention-fit-exponent fq468-attention-group)
           :do-not-induct t))
  :rule-classes nil)
