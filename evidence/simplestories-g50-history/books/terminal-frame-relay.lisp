(in-package "SV")

(include-book "terminal-layer-stream" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "post-attention-frame-capture" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-terminal-prefixes-match (layers prefixes count)
  (if (zp layers)
      t
    (and (equal (loghead 12 prefixes) count)
         (fq468-terminal-prefixes-match (1- layers) (logtail 12 prefixes) count))))

; The shell checks all six semantic prefixes after the layer service is
; idle. At the replay tail this is the transition to final RMS. Earlier
; replay positions return to tape read and are not in this window.
(defund fq468-terminal-tail-commit-clock (position shell k outs)
  (let* ((next (+ 2 k))
         (count (+ 1 position))
         (idle (equal (fq468-projection-tile-pin 'layer-busy shell k outs) 0)))
    (and (natp position) (< position 2048)
         (equal (fq468-projection-tile-pin 'phase shell k outs) 10)
         (equal (fq468-projection-tile-pin 'replay-position shell k outs) position)
         (equal (fq468-projection-tile-pin 'replay-position shell next outs) position)
         (equal (fq468-projection-tile-pin 'tape-count shell k outs) count)
         (equal (fq468-projection-tile-pin 'committed-count shell k outs) position)
         (implies idle
                  (fq468-terminal-prefixes-match 6 (fq468-projection-tile-pin 'layer-prefixes shell k outs) count))
         (equal (fq468-projection-tile-pin 'phase shell next outs) (if idle 11 10))
         (equal (fq468-projection-tile-pin 'committed-count shell next outs) (if idle count position))
         (implies idle (equal (fq468-projection-tile-pin 'hidden-valid shell next outs) 1)))))

(defthm fq468-final-rms-opens-at-a-committed-replay-tail
  (implies (and (fq468-terminal-tail-commit-clock position shell k outs)
                (equal (fq468-projection-tile-pin 'phase shell (+ 2 k) outs) 11))
           (and (equal (fq468-projection-tile-pin 'layer-busy shell k outs) 0)
                (fq468-terminal-prefixes-match 6 (fq468-projection-tile-pin 'layer-prefixes shell k outs)
                                              (+ 1 position))
                (equal (fq468-projection-tile-pin 'committed-count shell (+ 2 k) outs) (+ 1 position))
                (equal (fq468-projection-tile-pin 'hidden-valid shell (+ 2 k) outs) 1)))
  :hints (("Goal" :in-theory (e/d (fq468-terminal-tail-commit-clock) (fq468-terminal-prefixes-match))))
  :rule-classes nil)

(local
 (defthm fq468-terminal-capture-hold-preserves-the-watched-word
   (implies (and (natp n) (natp k)
                 (fq468-projection-scratch-hold-window n k 256 row ram outs))
            (and (equal (fq468-projection-scratch-cell 256 row ram (+ k (* 2 n)) outs)
                        (fq468-projection-scratch-cell 256 row ram k outs))
                 (equal (fq468-projection-tile-pin 'stored-exponent ram (+ k (* 2 n)) outs)
                        (fq468-projection-tile-pin 'stored-exponent ram k outs))))
   :hints (("Goal" :induct (fq468-projection-scratch-hold-window n k 256 row ram outs)
            :in-theory (enable fq468-projection-scratch-cell-clock)))
   :rule-classes nil))

(defthm fq468-final-rms-read-uses-the-retained-layer-five-capture
  (let* ((end (+ k (* 2 emit)))
         (commit (+ end (* 2 wait)))
         (read (+ 2 commit (* 2 later))))
    (implies (and (natp emit) (natp k) (natp row) (< row 256) (natp wait) (natp later)
                  (equal (fq468-projection-tile-pin 'phase seq k outs) 6)
                  (equal (fq468-projection-tile-pin 'stage seq k outs) 15)
                  (equal (fq468-projection-tile-pin 'stream-index seq k outs) 0)
                  (equal (fq468-projection-tile-pin 'stage seq end outs) 16)
                  (fq468-terminal-stream-window emit k position row values exponent seq datapath
                                                result shell hidden captured outs)
                  (fq468-projection-scratch-hold-window (+ wait 1 later) end 256 row captured outs)
                  (fq468-terminal-tail-commit-clock position shell commit outs)
                  (equal (fq468-projection-tile-pin 'phase shell (+ 2 commit) outs) 11)
                  (equal (fq468-projection-tile-pin 'phase shell read outs) 12)
                  (equal (fq468-projection-tile-pin 'replay-position shell read outs) position)
                  (equal (fq468-projection-tile-pin 'read captured read outs) 1)
                  (equal (fq468-projection-tile-pin 'read-row captured read outs) row)
                  (equal (fq468-projection-tile-pin 'read-word captured (+ 2 read) outs)
                         (fq468-projection-scratch-cell 256 row captured read outs)))
             (and (fq468-terminal-prefixes-match 6 (fq468-projection-tile-pin 'layer-prefixes shell commit outs)
                                                (+ 1 position))
                  (equal (fq468-projection-tile-pin 'read-word captured (+ 2 read) outs)
                         (loghead 16 (nth row values)))
                  (equal (fq468-projection-tile-pin 'stored-exponent captured read outs)
                         (loghead 8 exponent)))))
  :hints (("Goal"
           :use ((:instance fq468-terminal-commit-stage-follows-all-256-shell-captures
                            (n emit) (watch row))
                 (:instance fq468-final-rms-opens-at-a-committed-replay-tail
                            (k (+ k (* 2 emit) (* 2 wait))))
                 (:instance fq468-terminal-capture-hold-preserves-the-watched-word
                            (n (+ wait 1 later)) (k (+ k (* 2 emit))) (ram captured)))
           :in-theory (disable fq468-terminal-stream-window fq468-projection-scratch-hold-window
                               fq468-terminal-tail-commit-clock fq468-terminal-prefixes-match loghead nth)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-terminal-relay-rank (headp shell k outs)
  (if (equal (fq468-projection-tile-pin 'phase shell k outs) (if headp 20 14))
      256
    (nfix (fq468-projection-tile-pin 'stream-index shell k outs))))

; Final RMS and the vocabulary head use the same shell read/send
; sequence with distinct stages, scratch memories and consumers.
(defund fq468-terminal-relay-clock (headp values exponent shell ram consumer k outs)
  (let* ((next (+ 2 k))
         (phase (fq468-projection-tile-pin 'phase shell k outs))
         (row (fq468-projection-tile-pin 'stream-index shell k outs))
         (read-phase (if headp 18 12))
         (send-phase (if headp 19 13))
         (read (equal phase read-phase))
         (take (fq468-post-frame-input-take consumer k outs))
         (last (and take (equal row 255))))
    (and (or read (equal phase send-phase))
         (natp row) (< row 256)
         (implies read
                  (and (equal (fq468-projection-tile-pin 'read-row ram k outs) row)
                       (equal (fq468-projection-scratch-cell 256 row ram k outs)
                              (loghead 16 (nth row values)))))
         (equal (fq468-projection-tile-pin 'read-word ram next outs)
                (if read (fq468-projection-scratch-cell 256 row ram k outs)
                  (fq468-projection-tile-pin 'read-word ram k outs)))
         (equal (fq468-projection-tile-pin 'input-valid consumer k outs) (if read 0 1))
         (if headp
             (and (equal (fq468-projection-tile-pin 'layer consumer k outs) 7)
                  (equal (fq468-projection-tile-pin 'job consumer k outs) 7))
           (and (equal (fq468-projection-tile-pin 'layer consumer k outs) 5)
                (equal (fq468-projection-tile-pin 'norm-kind consumer k outs) 2)))
         (equal (fq468-projection-tile-pin 'stored-exponent ram k outs) (loghead 8 exponent))
         (equal (fq468-projection-tile-pin 'input-exponent consumer k outs)
                (fq468-projection-tile-pin 'stored-exponent ram k outs))
         (implies take
                  (and (equal (fq468-projection-tile-pin 'capture consumer k outs) 1)
                       (equal (fq468-projection-tile-pin 'input-row consumer k outs) row)
                       (equal (fq468-projection-tile-pin 'input-word consumer k outs)
                              (fq468-projection-tile-pin 'read-word ram k outs))
                       (not (equal (fq468-projection-tile-pin 'input-word consumer k outs) 32768))
                       (equal (fq468-projection-tile-pin 'input-last consumer k outs)
                              (if (equal row 255) 1 0))))
         (equal (fq468-projection-tile-pin 'stream-index shell next outs)
                (cond (last 0) (take (+ 1 row)) (t row)))
         (equal (fq468-projection-tile-pin 'phase shell next outs)
                (cond (last (if headp 20 14)) (take read-phase) (t send-phase))))))

(defun fq468-terminal-relay-window (n k headp values exponent shell ram consumer outs)
  (if (zp n)
      t
    (and (fq468-terminal-relay-clock headp values exponent shell ram consumer k outs)
         (fq468-terminal-relay-window (1- n) (+ 2 k) headp values exponent shell ram consumer outs))))

(defund fq468-terminal-relay-pending-word (headp values shell ram k outs)
  (implies (equal (fq468-projection-tile-pin 'phase shell k outs) (if headp 19 13))
           (equal (fq468-projection-tile-pin 'read-word ram k outs)
                  (loghead 16 (nth (fq468-projection-tile-pin 'stream-index shell k outs) values)))))

(local
 (defthm fq468-terminal-relay-clock-advances-only-on-the-current-capture
   (let ((rank (fq468-terminal-relay-rank headp shell k outs))
         (take (fq468-post-frame-input-take consumer k outs))
         (next (+ 2 k)))
     (implies (and (fq468-terminal-relay-clock headp values exponent shell ram consumer k outs)
                   (fq468-terminal-relay-pending-word headp values shell ram k outs))
              (and (equal (fq468-terminal-relay-rank headp shell next outs) (+ rank (if take 1 0)))
                   (fq468-terminal-relay-pending-word headp values shell ram next outs)
                   (implies take (equal (fq468-post-frame-input-record consumer k outs)
                                        (list rank (loghead 16 (nth rank values))
                                              (loghead 8 exponent) (if (equal rank 255) 1 0)))))))
   :hints (("Goal" :in-theory (e/d (fq468-terminal-relay-clock fq468-terminal-relay-rank
                                    fq468-terminal-relay-pending-word fq468-post-frame-input-take
                                    fq468-post-frame-input-record)
                                   (loghead nth))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-terminal-relay-captures-the-ordered-scratch-frame
  (let ((rank (fq468-terminal-relay-rank headp shell k outs))
        (records (fq468-post-frame-input-records n k consumer outs)))
    (implies (and (natp n) (natp k)
                  (fq468-terminal-relay-window n k headp values exponent shell ram consumer outs)
                  (fq468-terminal-relay-pending-word headp values shell ram k outs))
             (and (equal (fq468-terminal-relay-rank headp shell (+ k (* 2 n)) outs) (+ rank (len records)))
                  (equal records (fq468-post-frame-reference-records (len records) rank values exponent)))))
  :hints (("Goal" :induct (fq468-terminal-relay-window n k headp values exponent shell ram consumer outs)
           :in-theory (disable fq468-terminal-relay-clock fq468-terminal-relay-rank
                               fq468-terminal-relay-pending-word fq468-post-frame-input-record
                               fq468-post-frame-input-take loghead nth))
          ("Subgoal *1/2" :use (fq468-terminal-relay-clock-advances-only-on-the-current-capture)))
  :rule-classes nil)

(defthm fq468-terminal-relay-completion-carries-all-256-inputs
  (let ((records (fq468-post-frame-input-records n k consumer outs)))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) (if headp 18 12))
                  (equal (fq468-projection-tile-pin 'stream-index shell k outs) 0)
                  (equal (fq468-projection-tile-pin 'phase shell (+ k (* 2 n)) outs) (if headp 20 14))
                  (fq468-terminal-relay-window n k headp values exponent shell ram consumer outs))
             (and (equal (len records) 256)
                  (equal records (fq468-post-frame-reference-records 256 0 values exponent)))))
  :hints (("Goal" :use (fq468-terminal-relay-captures-the-ordered-scratch-frame)
           :in-theory (e/d (fq468-terminal-relay-rank fq468-terminal-relay-pending-word)
                           (fq468-terminal-relay-window fq468-post-frame-reference-records
                            fq468-post-frame-input-records))
           :do-not-induct t))
  :rule-classes nil)
