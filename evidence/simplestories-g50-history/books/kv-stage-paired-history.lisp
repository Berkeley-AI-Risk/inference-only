(in-package "SV")

(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-stage-takes-pair (writer k outs)
  (and (equal (fq468-projection-tile-pin 'payload-valid writer k outs) 1)
       (equal (fq468-projection-tile-pin 'payload-ready writer k outs) 1)))

(defund fq468-kv-stage-pair (writer k outs)
  (list (fq468-projection-tile-pin 'coordinate writer k outs)
        (logext 16 (fq468-projection-tile-pin 'key writer k outs))
        (logext 16 (fq468-projection-tile-pin 'value writer k outs))
        (fq468-projection-tile-pin 'last writer k outs)))

(defund fq468-kv-stage-cursor (datapath k outs)
  (if (equal (fq468-projection-tile-pin 'input-done datapath k outs) 1)
      128
    (nfix (fq468-projection-tile-pin 'input-index datapath k outs))))

(local (defthm fq468-kv-stage-cursor-is-natural
  (natp (fq468-kv-stage-cursor datapath k outs))
  :hints (("Goal" :in-theory (enable fq468-kv-stage-cursor)))
  :rule-classes :type-prescription))

; After the accepted stage descriptor, both RAM requests use the same
; cursor and establish one pending pair. Its two response registers only
; change at that request. A stalled pair keeps its cursor and data.
(defund fq468-kv-stage-clock-contacts (datapath writer key-ram value-ram k outs)
  (let* ((next (+ 2 k))
         (row (fq468-projection-tile-pin 'input-index datapath k outs))
         (pending (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 1))
         (done (equal (fq468-projection-tile-pin 'input-done datapath k outs) 1))
         (take (fq468-kv-stage-takes-pair writer k outs))
         (read (and (not done) (not pending))))
    (and (equal (fq468-projection-tile-pin 'phase datapath k outs) 4)
         (equal (fq468-projection-tile-pin 'stage datapath k outs) 6)
         (equal (fq468-projection-tile-pin 'service-started datapath k outs) 1)
         (natp row) (< row 128)
         (equal (fq468-projection-tile-pin 'payload-valid writer k outs) (if (and (not done) pending) 1 0))
         (equal (fq468-projection-tile-pin 'read key-ram k outs) (if read 1 0))
         (equal (fq468-projection-tile-pin 'read value-ram k outs) (if read 1 0))
         (implies read
                  (and (equal (fq468-projection-tile-pin 'read-row key-ram k outs) row)
                       (equal (fq468-projection-tile-pin 'read-row value-ram k outs) row)))
         (equal (fq468-projection-tile-pin 'coordinate writer k outs) row)
         (equal (fq468-projection-tile-pin 'key writer k outs) (fq468-projection-tile-pin 'read-word key-ram k outs))
         (equal (fq468-projection-tile-pin 'value writer k outs) (fq468-projection-tile-pin 'read-word value-ram k outs))
         (equal (fq468-projection-tile-pin 'last writer k outs) (if (equal row 127) 1 0))
         (equal (fq468-projection-tile-pin 'pair-pending datapath next outs) (if (and (not take) (or pending read)) 1 0))
         (equal (fq468-projection-tile-pin 'input-index datapath next outs) (if (and take (< row 127)) (+ 1 row) row))
         (equal (fq468-projection-tile-pin 'input-done datapath next outs)
                (if (or done (and take (equal row 127))) 1 0)))))

(defund fq468-kv-stage-clock (datapath writer key-ram value-ram keys values k outs)
  (let* ((next (+ 2 k))
         (row (fq468-projection-tile-pin 'input-index datapath k outs))
         (read (equal (fq468-projection-tile-pin 'read key-ram k outs) 1)))
    (and (fq468-kv-stage-clock-contacts datapath writer key-ram value-ram k outs)
         (equal (logext 16 (fq468-projection-tile-pin 'read-word key-ram next outs))
                (if read (nth row keys) (logext 16 (fq468-projection-tile-pin 'read-word key-ram k outs))))
         (equal (logext 16 (fq468-projection-tile-pin 'read-word value-ram next outs))
                (if read (nth row values) (logext 16 (fq468-projection-tile-pin 'read-word value-ram k outs)))))))

(defun fq468-kv-stage-window (n k datapath writer key-ram value-ram keys values outs)
  (if (zp n)
      t
    (and (fq468-kv-stage-clock datapath writer key-ram value-ram keys values k outs)
         (fq468-kv-stage-window (1- n) (+ 2 k) datapath writer key-ram value-ram keys values outs))))

(defund fq468-kv-stage-pending-pair-matches-its-read (datapath key-ram value-ram keys values k outs)
  (let ((row (fq468-projection-tile-pin 'input-index datapath k outs)))
    (implies (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 1)
             (and (equal (logext 16 (fq468-projection-tile-pin 'read-word key-ram k outs)) (nth row keys))
                  (equal (logext 16 (fq468-projection-tile-pin 'read-word value-ram k outs)) (nth row values))))))

(defun fq468-kv-stage-accepted-pairs (n k writer outs)
  (if (zp n)
      nil
    (let ((tail (fq468-kv-stage-accepted-pairs (1- n) (+ 2 k) writer outs)))
      (if (fq468-kv-stage-takes-pair writer k outs)
          (cons (fq468-kv-stage-pair writer k outs) tail)
        tail))))

(defun fq468-kv-stage-reference-pairs (count row keys values)
  (if (zp count)
      nil
    (cons (list row (nth row keys) (nth row values) (if (equal row 127) 1 0))
          (fq468-kv-stage-reference-pairs (1- count) (+ 1 row) keys values))))

(local (defthm fq468-kv-stage-clock-preserves-one-pair-and-its-rank
  (let ((row (fq468-kv-stage-cursor datapath k outs))
        (take (fq468-kv-stage-takes-pair writer k outs)))
    (implies (and (fq468-kv-stage-clock datapath writer key-ram value-ram keys values k outs)
                  (fq468-kv-stage-pending-pair-matches-its-read datapath key-ram value-ram keys values k outs))
             (and (fq468-kv-stage-pending-pair-matches-its-read datapath key-ram value-ram keys values (+ 2 k) outs)
                  (equal (fq468-kv-stage-cursor datapath (+ 2 k) outs) (+ row (if take 1 0)))
                  (implies take
                           (equal (fq468-kv-stage-pair writer k outs)
                                  (list row (nth row keys) (nth row values) (if (equal row 127) 1 0)))))))
  :hints (("Goal" :in-theory (e/d (fq468-kv-stage-clock fq468-kv-stage-clock-contacts fq468-kv-stage-pending-pair-matches-its-read
                                  fq468-kv-stage-pair fq468-kv-stage-cursor fq468-kv-stage-takes-pair)
                                 (logext nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-kv-stage-captures-the-ordered-pairs-from-the-retained-frames
  (let* ((row (fq468-kv-stage-cursor datapath k outs))
         (pairs (fq468-kv-stage-accepted-pairs n k writer outs)))
    (implies (and (natp n) (natp k)
                  (fq468-kv-stage-window n k datapath writer key-ram value-ram keys values outs)
                  (fq468-kv-stage-pending-pair-matches-its-read datapath key-ram value-ram keys values k outs))
             (and (equal (fq468-kv-stage-cursor datapath (+ k (* 2 n)) outs) (+ row (len pairs)))
                  (equal pairs (fq468-kv-stage-reference-pairs (len pairs) row keys values)))))
  :hints (("Goal" :induct (fq468-kv-stage-window n k datapath writer key-ram value-ram keys values outs)
           :in-theory (disable fq468-kv-stage-clock fq468-kv-stage-pending-pair-matches-its-read
                               fq468-kv-stage-cursor fq468-kv-stage-pair nth logext))
          ("Subgoal *1/2" :use (fq468-kv-stage-clock-preserves-one-pair-and-its-rank)))
  :rule-classes nil)

(defthm fq468-kv-stage-completion-retires-all-coordinate-pairs
  (let ((pairs (fq468-kv-stage-accepted-pairs n k writer outs)))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-index datapath k outs) 0)
                  (fq468-kv-stage-window n k datapath writer key-ram value-ram keys values outs)
                  (equal (fq468-projection-tile-pin 'input-done datapath (+ k (* 2 n)) outs) 1))
             (and (equal (len pairs) 128)
                  (equal pairs (fq468-kv-stage-reference-pairs 128 0 keys values)))))
  :hints (("Goal" :use (fq468-kv-stage-captures-the-ordered-pairs-from-the-retained-frames)
           :in-theory (e/d (fq468-kv-stage-cursor fq468-kv-stage-pending-pair-matches-its-read)
                           (fq468-kv-stage-window fq468-kv-stage-accepted-pairs fq468-kv-stage-reference-pairs))
           :do-not-induct t))
  :rule-classes nil)
