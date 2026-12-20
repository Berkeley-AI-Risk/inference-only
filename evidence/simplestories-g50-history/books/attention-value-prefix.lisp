(in-package "SV")

(include-book "kv-stage-retained-sources" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-attention-value-first-fit (value exponent)
  (let* ((magnitude (loghead 15 (abs value)))
         (required (+ exponent (integer-length magnitude) -15)))
    (if (equal value 0)
        -32
      (max -32 (min 31 required)))))

(defund fq468-attention-fit-empty ()
  (cons nil -32))

(defund fq468-attention-fit-merge (prior pending)
  (cons (or (car prior) (car pending)) (max (cdr prior) (cdr pending))))

(defund fq468-attention-fit-add-value (value exponent summary)
  (fq468-attention-fit-merge
   summary (cons (not (equal value 0)) (fq468-attention-value-first-fit value exponent))))

(defund fq468-attention-fit-exponent (summary)
  (if (car summary) (cdr summary) 0))

(defun fq468-attention-fit-pair-history (pairs head exponent summary)
  (if (endp pairs)
      summary
    (let* ((pair (car pairs))
           (updated (if (equal (logtail 6 (first pair)) head)
                        (fq468-attention-fit-add-value (third pair) exponent summary)
                      summary)))
      (fq468-attention-fit-pair-history (cdr pairs) head exponent updated))))

(defund fq468-attention-value-frame-reference-fit (head value-source)
  (fq468-attention-fit-pair-history
   (fq468-kv-stage-reference-pairs 128 0 nil (fifth value-source))
   head (sixth value-source) (fq468-attention-fit-empty)))

; Use one head's pending maximum/nonzero observation. The live summary
; input must coincide with the actual stage capture of the signed V word.
(defund fq468-attention-fit-pending (head-pins k outs)
  (cons (equal (fq468-projection-tile-pin 'pending-nonzero head-pins k outs) 1)
        (logext 8 (fq468-projection-tile-pin 'pending-maximum head-pins k outs))))

(defund fq468-attention-fit-stage-clock (head head-pins prefix cache exponent k outs)
  (let* ((take (fq468-kv-stage-takes-pair cache k outs))
         (pair (fq468-kv-stage-pair cache k outs))
         (selected (and take (equal (logtail 6 (first pair)) head)))
         (summary (fq468-attention-fit-pending head-pins k outs)))
    (and (equal (fq468-projection-tile-pin 'stage-value-valid prefix k outs) (if take 1 0))
         (implies take
                  (and (equal (fq468-projection-tile-pin 'coordinate prefix k outs) (first pair))
                       (equal (logext 16 (fq468-projection-tile-pin 'value prefix k outs)) (third pair))
                       (equal (logext 8 (fq468-projection-tile-pin 'exponent prefix k outs)) exponent)))
         (equal (fq468-attention-fit-pending head-pins (+ 2 k) outs)
                (if selected (fq468-attention-fit-add-value (third pair) exponent summary) summary)))))

(defun fq468-attention-fit-stage-window (n k head head-pins prefix cache exponent outs)
  (if (zp n)
      t
    (and (fq468-attention-fit-stage-clock head head-pins prefix cache exponent k outs)
         (fq468-attention-fit-stage-window (1- n) (+ 2 k) head head-pins prefix cache exponent outs))))

(defthm fq468-attention-pending-fit-follows-accepted-value-coordinates
  (implies (and (natp n) (natp k)
                (fq468-attention-fit-stage-window n k head head-pins prefix cache exponent outs))
           (equal (fq468-attention-fit-pending head-pins (+ k (* 2 n)) outs)
                  (fq468-attention-fit-pair-history
                   (fq468-kv-stage-accepted-pairs n k cache outs) head exponent
                   (fq468-attention-fit-pending head-pins k outs))))
  :hints (("Goal" :induct (fq468-attention-fit-stage-window n k head head-pins prefix cache exponent outs)
           :in-theory (e/d (fq468-attention-fit-stage-clock)
                           (fq468-kv-stage-takes-pair fq468-kv-stage-pair logext logtail))))
  :rule-classes nil)

(local (defun fq468-attention-value-fit-induct (count row head exponent vals summary)
  (if (zp count)
      summary
    (fq468-attention-value-fit-induct
     (1- count) (+ 1 row) head exponent vals
     (if (equal (logtail 6 row) head)
         (fq468-attention-fit-add-value (nth row vals) exponent summary)
       summary)))))

(local (defthm fq468-attention-fit-takes-the-first-reference-value
  (implies (not (zp count))
           (equal (fq468-attention-fit-pair-history
                   (fq468-kv-stage-reference-pairs count row keys vals) head exponent summary)
                  (fq468-attention-fit-pair-history
                   (fq468-kv-stage-reference-pairs (1- count) (+ 1 row) keys vals) head exponent
                   (if (equal (logtail 6 row) head)
                       (fq468-attention-fit-add-value (nth row vals) exponent summary)
                     summary))))
  :hints (("Goal" :expand ((fq468-kv-stage-reference-pairs count row keys vals))
           :in-theory (disable logtail nth)
           :do-not-induct t))))

(local (defthm fq468-attention-value-fit-is-independent-of-key-words
  (equal (fq468-attention-fit-pair-history
          (fq468-kv-stage-reference-pairs count row keys vals) head exponent summary)
         (fq468-attention-fit-pair-history
          (fq468-kv-stage-reference-pairs count row nil vals) head exponent summary))
  :hints (("Goal"
           :induct (fq468-attention-value-fit-induct count row head exponent vals summary)
           :in-theory (disable logtail nth)))
  :rule-classes nil))

(local (in-theory (disable fq468-attention-fit-takes-the-first-reference-value)))

(defthm fq468-attention-pending-fit-is-from-the-retained-value-frame
  (let* ((end (+ k (* 2 n)))
         (exponent (sixth value-source)))
    (implies (and (natp n) (natp k)
                  (equal (fq468-attention-fit-pending head-pins k outs) (fq468-attention-fit-empty))
                  (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-index datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath end outs) 1)
                  (fq468-kv-stage-retained-window n k datapath cache key-source value-source outs)
                  (fq468-attention-fit-stage-window n k head head-pins prefix cache exponent outs))
             (equal (fq468-attention-fit-pending head-pins end outs)
                    (fq468-attention-value-frame-reference-fit head value-source))))
  :hints (("Goal"
           :use ((:instance fq468-kv-stage-completion-captures-both-retained-normalized-frames (writer cache))
                 (:instance fq468-attention-pending-fit-follows-accepted-value-coordinates
                            (exponent (sixth value-source)))
                 (:instance fq468-attention-value-fit-is-independent-of-key-words
                            (count 128) (row 0) (keys (fifth key-source)) (vals (fifth value-source))
                            (exponent (sixth value-source)) (summary (fq468-attention-fit-empty))))
           :in-theory (e/d (fq468-attention-value-frame-reference-fit)
                           (fq468-attention-fit-stage-window fq468-kv-stage-retained-window fq468-kv-stage-accepted-pairs
                            fq468-attention-fit-pair-history fq468-kv-stage-reference-pairs))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-attention-fit-committed (layer-head-pins k outs)
  (cons (equal (fq468-projection-tile-pin 'committed-nonzero layer-head-pins k outs) 1)
        (logext 8 (fq468-projection-tile-pin 'committed-maximum layer-head-pins k outs))))

(defund fq468-attention-fit-revoked (prefix k outs)
  (or (equal (fq468-projection-tile-pin 'reset-n prefix k outs) 0)
      (equal (fq468-projection-tile-pin 'clear prefix k outs) 1)))

(defund fq468-attention-fit-commits-layer (layer prefix k outs)
  (and (equal (fq468-projection-tile-pin 'commit prefix k outs) 1)
       (equal (fq468-projection-tile-pin 'layer prefix k outs) layer)
       (equal (fq468-projection-tile-pin 'live prefix k outs) 1)))

; COMMIT carries one frame witness in chronological order. Window clocks
; account for any finite holds, canceled intervals, or different layers.
(defun fq468-attention-fit-commit-window (n k layer head layer-head-pins prefix frames outs)
  (if (zp n)
      (equal frames nil)
    (let* ((revoked (fq468-attention-fit-revoked prefix k outs))
           (commit (and (not revoked) (fq468-attention-fit-commits-layer layer prefix k outs)))
           (summary (fq468-attention-fit-committed layer-head-pins k outs)))
      (and (implies commit
                    (and (consp frames)
                         (equal (fq468-attention-fit-pending layer-head-pins k outs)
                                (fq468-attention-value-frame-reference-fit head (car frames)))))
           (equal (fq468-attention-fit-committed layer-head-pins (+ 2 k) outs)
                  (cond (revoked (fq468-attention-fit-empty))
                        (commit (fq468-attention-fit-merge summary
                                  (fq468-attention-fit-pending layer-head-pins k outs)))
                        (t summary)))
           (fq468-attention-fit-commit-window
            (1- n) (+ 2 k) layer head layer-head-pins prefix (if commit (cdr frames) frames) outs)))))

(defun fq468-attention-fit-reference-prefix (n k layer head prefix frames fit outs)
  (if (zp n)
      fit
    (let* ((revoked (fq468-attention-fit-revoked prefix k outs))
           (commit (and (not revoked) (fq468-attention-fit-commits-layer layer prefix k outs)))
           (next (cond (revoked (fq468-attention-fit-empty))
                       (commit (fq468-attention-fit-merge fit (fq468-attention-value-frame-reference-fit head (car frames))))
                       (t fit))))
      (fq468-attention-fit-reference-prefix
       (1- n) (+ 2 k) layer head prefix (if commit (cdr frames) frames) next outs))))

(defthm fq468-attention-committed-fit-follows-the-live-value-frame-prefix
  (implies (and (natp n) (natp k)
                (fq468-attention-fit-commit-window n k layer head layer-head-pins prefix frames outs))
           (equal (fq468-attention-fit-committed layer-head-pins (+ k (* 2 n)) outs)
                  (fq468-attention-fit-reference-prefix
                   n k layer head prefix frames (fq468-attention-fit-committed layer-head-pins k outs) outs)))
  :hints (("Goal"
           :induct (fq468-attention-fit-commit-window n k layer head layer-head-pins prefix frames outs)
           :in-theory (disable fq468-attention-fit-committed fq468-attention-value-frame-reference-fit)))
  :rule-classes nil)

(defthm fq468-attention-start-fits-the-committed-and-pending-value-frames
  (let* ((end (+ k (* 2 n)))
         (committed (fq468-attention-fit-reference-prefix
                     n k layer head prefix frames (fq468-attention-fit-empty) outs))
         (pending (fq468-attention-value-frame-reference-fit head value-source)))
    (implies (and (natp n) (natp k)
                  (equal (fq468-attention-fit-committed layer-head-pins k outs) (fq468-attention-fit-empty))
                  (fq468-attention-fit-commit-window n k layer head layer-head-pins prefix frames outs)
                  (equal (fq468-attention-fit-pending layer-head-pins end outs) pending)
                  (equal (fq468-projection-tile-pin 'read-valid prefix end outs) 1)
                  (equal (logext 8 (fq468-projection-tile-pin 'target-exponent layer-head-pins end outs))
                         (fq468-attention-fit-exponent
                          (fq468-attention-fit-merge (fq468-attention-fit-committed layer-head-pins end outs)
                                                    (fq468-attention-fit-pending layer-head-pins end outs)))))
             (equal (logext 8 (fq468-projection-tile-pin 'target-exponent layer-head-pins end outs))
                    (fq468-attention-fit-exponent (fq468-attention-fit-merge committed pending)))))
  :hints (("Goal"
           :use (fq468-attention-committed-fit-follows-the-live-value-frame-prefix)
           :in-theory (disable fq468-attention-fit-reference-prefix fq468-attention-fit-commit-window
                               fq468-attention-fit-pending fq468-attention-fit-committed fq468-attention-value-frame-reference-fit
                               fq468-attention-fit-exponent fq468-attention-fit-merge logext)
           :do-not-induct t))
  :rule-classes nil)
