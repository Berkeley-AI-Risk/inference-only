(in-package "SV")

(include-book "kv-stage-paired-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-scratch-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; A source describes a completed normalizer capture as
; (first-clock clocks normalizer scratch-ram reference-words exponent).
; A stage read uses the watched cell from that capture, including arbitrary
; interstage time during which neither that cell nor its exponent changes.
(defund fq468-kv-retained-source-read (source stage datapath row k outs)
  (let* ((start (first source)) (clocks (second source))
         (normalizer (third source)) (ram (fourth source))
         (words (fifth source)) (exponent (sixth source))
         (rows (fq468-projection-scratch-rows stage))
         (end (+ start (* 2 clocks)))
         (gap (/ (- k end) 2)))
    (and (natp k) (natp start) (natp clocks) (natp gap)
         (natp row) (< row rows)
         (signed-byte-p 16 (nth row words))
         (equal (fq468-projection-scratch-accepted-count clocks start normalizer outs) rows)
         (fq468-projection-scratch-capture-window clocks start stage 0 row words exponent normalizer datapath ram outs)
         (fq468-projection-scratch-hold-window gap end rows row ram outs)
         (equal (fq468-projection-tile-pin 'read ram k outs) 1)
         (equal (fq468-projection-tile-pin 'read-row ram k outs) row)
         (equal (fq468-projection-tile-pin 'read-word ram (+ 2 k) outs)
                (fq468-projection-scratch-cell rows row ram k outs)))))

(defthm fq468-kv-retained-source-returns-the-normalized-word-and-exponent
  (implies (fq468-kv-retained-source-read source stage datapath row k outs)
           (and (equal (logext 16 (fq468-projection-tile-pin 'read-word (fourth source) (+ 2 k) outs))
                       (nth row (fifth source)))
                (equal (fq468-projection-tile-pin 'stored-exponent (fourth source) k outs)
                       (loghead 8 (sixth source)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-scratch-read-delivers-the-completed-frame-word
                            (n (second source)) (k (first source))
                            (gap (/ (- k (+ (first source) (* 2 (second source)))) 2))
                            (normalizer (third source)) (ram (fourth source))
                            (values (fifth source)) (exponent (sixth source))))
           :in-theory (e/d (fq468-kv-retained-source-read)
                           (fq468-projection-scratch-rows
                            fq468-projection-scratch-accepted-count fq468-projection-scratch-capture-window
                            fq468-projection-scratch-hold-window nth logext loghead))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-stage-retained-clock (datapath writer key-source value-source k outs)
  (let ((row (fq468-projection-tile-pin 'input-index datapath k outs))
        (key-ram (fourth key-source))
        (value-ram (fourth value-source)))
    (and (fq468-kv-stage-clock-contacts datapath writer key-ram value-ram k outs)
         (if (equal (fq468-projection-tile-pin 'read key-ram k outs) 1)
             (and (fq468-kv-retained-source-read key-source 5 datapath row k outs)
                  (fq468-kv-retained-source-read value-source 3 datapath row k outs))
           (and (equal (fq468-projection-tile-pin 'read-word key-ram (+ 2 k) outs)
                       (fq468-projection-tile-pin 'read-word key-ram k outs))
                (equal (fq468-projection-tile-pin 'read-word value-ram (+ 2 k) outs)
                       (fq468-projection-tile-pin 'read-word value-ram k outs)))))))

(defthm fq468-kv-stage-read-from-retained-normalizer-results-supplies-the-pair-clock
  (implies (fq468-kv-stage-retained-clock datapath writer key-source value-source k outs)
           (fq468-kv-stage-clock datapath writer (fourth key-source) (fourth value-source)
                                 (fifth key-source) (fifth value-source) k outs))
  :hints (("Goal"
           :use ((:instance fq468-kv-retained-source-returns-the-normalized-word-and-exponent
                            (source key-source) (stage 5) (row (fq468-projection-tile-pin 'input-index datapath k outs)))
                 (:instance fq468-kv-retained-source-returns-the-normalized-word-and-exponent
                            (source value-source) (stage 3) (row (fq468-projection-tile-pin 'input-index datapath k outs))))
           :in-theory (e/d (fq468-kv-stage-retained-clock fq468-kv-stage-clock)
                           (fq468-kv-stage-clock-contacts fq468-kv-retained-source-read logext loghead nth))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-stage-retained-window (n k datapath writer key-source value-source outs)
  (if (zp n)
      t
    (and (fq468-kv-stage-retained-clock datapath writer key-source value-source k outs)
         (fq468-kv-stage-retained-window (1- n) (+ 2 k) datapath writer key-source value-source outs))))

(local (defthm fq468-kv-retained-clock-window-uses-the-two-normalized-frames
  (implies (fq468-kv-stage-retained-window n k datapath writer key-source value-source outs)
           (fq468-kv-stage-window n k datapath writer (fourth key-source) (fourth value-source)
                                  (fifth key-source) (fifth value-source) outs))
  :hints (("Goal" :induct (fq468-kv-stage-retained-window n k datapath writer key-source value-source outs))
          ("Subgoal *1/2" :use (fq468-kv-stage-read-from-retained-normalizer-results-supplies-the-pair-clock)))
  :rule-classes nil))

(defthm fq468-kv-stage-completion-captures-both-retained-normalized-frames
  (let ((pairs (fq468-kv-stage-accepted-pairs n k writer outs)))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-index datapath k outs) 0)
                  (fq468-kv-stage-retained-window n k datapath writer key-source value-source outs)
                  (equal (fq468-projection-tile-pin 'input-done datapath (+ k (* 2 n)) outs) 1))
             (and (equal (len pairs) 128)
                  (equal pairs (fq468-kv-stage-reference-pairs
                                128 0 (fifth key-source) (fifth value-source))))))
  :hints (("Goal"
           :use (fq468-kv-retained-clock-window-uses-the-two-normalized-frames
                 (:instance fq468-kv-stage-completion-retires-all-coordinate-pairs
                            (key-ram (fourth key-source)) (value-ram (fourth value-source))
                            (keys (fifth key-source)) (values (fifth value-source))))
           :in-theory (disable fq468-kv-stage-window fq468-kv-stage-retained-window
                               fq468-kv-stage-accepted-pairs fq468-kv-stage-reference-pairs)
           :do-not-induct t))
  :rule-classes nil)
