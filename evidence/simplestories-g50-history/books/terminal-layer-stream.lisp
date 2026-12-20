(in-package "SV")

(include-book "post-attention-frame-store" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-terminal-stream-rank (seq k outs)
  (if (equal (fq468-projection-tile-pin 'stage seq k outs) 16)
      256
    (nfix (fq468-projection-tile-pin 'stream-index seq k outs))))

(defund fq468-terminal-result-take (result k outs)
  (and (equal (fq468-projection-tile-pin 'valid result k outs) 1)
       (equal (fq468-projection-tile-pin 'ready result k outs) 1)))

; Layer five leaves stage 15 only after sending every hidden word to
; the token shell. The idle datapath reads the same hidden coordinate
; again during a held result. The sampled RAM word stays owned by it.
(defund fq468-terminal-stream-clock (position watch values exponent seq datapath result shell hidden captured k outs)
  (let* ((next (+ 2 k))
         (phase (fq468-projection-tile-pin 'phase seq k outs))
         (row (fq468-projection-tile-pin 'stream-index seq k outs))
         (take (fq468-terminal-result-take result k outs))
         (last (and take (equal row 255)))
         (word (fq468-projection-tile-pin 'read-word hidden k outs)))
    (and (member-equal phase '(4 6))
         (equal (fq468-projection-tile-pin 'stage seq k outs) 15)
         (equal (fq468-projection-tile-pin 'layer seq k outs) 5)
         (equal (fq468-projection-tile-pin 'position seq k outs) position)
         (equal (fq468-projection-tile-pin 'position seq next outs) position)
         (equal (fq468-projection-tile-pin 'layer seq next outs) 5)
         (equal (fq468-projection-tile-pin 'phase datapath k outs) 0)
         (equal (fq468-projection-tile-pin 'commit-valid datapath k outs) 0)
         (equal (fq468-projection-tile-pin 'phase shell k outs) 8)
         (equal (fq468-projection-tile-pin 'replay-position shell k outs) position)
         (equal (fq468-projection-tile-pin 'replay-position shell next outs) position)
         (natp row) (< row 256)
         (equal (fq468-projection-tile-pin 'capture-index shell k outs) row)
         (equal (fq468-projection-tile-pin 'read hidden k outs) 1)
         (equal (fq468-projection-tile-pin 'read-row hidden k outs) row)
         (equal (fq468-projection-scratch-cell 256 row hidden k outs) (loghead 16 (nth row values)))
         (equal (fq468-projection-tile-pin 'read-word hidden next outs)
                (fq468-projection-scratch-cell 256 row hidden k outs))
         (equal (fq468-projection-tile-pin 'stored-exponent hidden k outs) (loghead 8 exponent))
         (equal (fq468-projection-tile-pin 'valid result k outs) (if (equal phase 4) 1 0))
         (implies (equal phase 4)
                  (and (equal (fq468-projection-tile-pin 'row result k outs) row)
                       (equal (fq468-projection-tile-pin 'word result k outs) word)
                       (not (equal word 32768))
                       (equal (fq468-projection-tile-pin 'exponent result k outs) (loghead 8 exponent))
                       (implies (not (equal row 0))
                                (equal (fq468-projection-tile-pin 'stored-exponent captured k outs)
                                       (loghead 8 exponent)))
                       (equal (fq468-projection-tile-pin 'last result k outs) (if (equal row 255) 1 0))))
         (equal (fq468-projection-tile-pin 'write captured k outs) (if take 1 0))
         (implies take
                  (and (equal (fq468-projection-tile-pin 'write-row captured k outs) row)
                       (equal (fq468-projection-tile-pin 'write-word captured k outs) word)))
         (equal (fq468-projection-tile-pin 'stored-exponent captured next outs)
                (if (and take (equal row 0)) (loghead 8 exponent)
                  (fq468-projection-tile-pin 'stored-exponent captured k outs)))
         (equal (fq468-projection-tile-pin 'phase seq next outs)
                (cond (last 2) (take 6) (t 4)))
         (equal (fq468-projection-tile-pin 'stage seq next outs) (if last 16 15))
         (equal (fq468-projection-tile-pin 'phase shell next outs) (if last 9 8))
         (equal (fq468-projection-tile-pin 'stream-index seq next outs)
                (cond (last 0) (take (+ 1 row)) (t row)))
         (equal (fq468-projection-tile-pin 'capture-index shell next outs)
                (fq468-projection-tile-pin 'stream-index seq next outs))
         (fq468-projection-scratch-cell-clock 256 watch captured k outs))))

(defun fq468-terminal-stream-window
    (n k position watch values exponent seq datapath result shell hidden captured outs)
  (if (zp n)
      t
    (and (fq468-terminal-stream-clock position watch values exponent seq datapath result shell hidden captured k outs)
         (fq468-terminal-stream-window (1- n) (+ 2 k) position watch values exponent
                                        seq datapath result shell hidden captured outs))))

(defund fq468-terminal-result-read-is-current (values seq hidden k outs)
  (implies (equal (fq468-projection-tile-pin 'phase seq k outs) 4)
           (equal (fq468-projection-tile-pin 'read-word hidden k outs)
                  (loghead 16 (nth (fq468-projection-tile-pin 'stream-index seq k outs) values)))))

(defun fq468-terminal-result-count (n k result outs)
  (if (zp n)
      0
    (+ (if (fq468-terminal-result-take result k outs) 1 0)
       (fq468-terminal-result-count (1- n) (+ 2 k) result outs))))

(local
 (defthm fq468-terminal-stream-clock-keeps-the-read-and-writes-the-selected-lane
   (let ((rank (fq468-terminal-stream-rank seq k outs))
         (take (fq468-terminal-result-take result k outs))
         (next (+ 2 k)))
     (implies (and (fq468-terminal-stream-clock position watch values exponent seq datapath result shell hidden captured k outs)
                   (fq468-terminal-result-read-is-current values seq hidden k outs))
              (and (equal (fq468-terminal-stream-rank seq next outs) (+ rank (if take 1 0)))
                   (fq468-terminal-result-read-is-current values seq hidden next outs)
                   (equal (fq468-projection-scratch-cell 256 watch captured next outs)
                          (if (and take (equal watch rank)) (loghead 16 (nth watch values))
                            (fq468-projection-scratch-cell 256 watch captured k outs)))
                   (implies (and take (equal rank 255))
                            (and (equal (fq468-projection-tile-pin 'phase shell next outs) 9)
                                 (equal (fq468-projection-tile-pin 'stored-exponent captured next outs)
                                        (loghead 8 exponent)))))))
   :hints (("Goal" :in-theory (e/d (fq468-terminal-stream-clock fq468-terminal-stream-rank
                                    fq468-terminal-result-read-is-current fq468-projection-scratch-cell-clock
                                    fq468-terminal-result-take)
                                   (loghead nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-terminal-stream-window-stops-before-a-stage-16-clock
   (implies (and (posp n)
                 (fq468-terminal-stream-window n k position watch values exponent
                                               seq datapath result shell hidden captured outs))
            (< (fq468-terminal-stream-rank seq k outs) 256))
   :hints (("Goal"
            :expand ((fq468-terminal-stream-window n k position watch values exponent
                                                    seq datapath result shell hidden captured outs))
            :in-theory (enable fq468-terminal-stream-clock fq468-terminal-stream-rank)))
   :rule-classes nil))

(defthm fq468-terminal-stream-retains-the-ordered-captured-words
  (let* ((rank (fq468-terminal-stream-rank seq k outs))
         (count (fq468-terminal-result-count n k result outs))
         (end (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (natp watch) (< watch 256)
                  (fq468-terminal-result-read-is-current values seq hidden k outs)
                  (fq468-terminal-stream-window n k position watch values exponent
                                                seq datapath result shell hidden captured outs))
             (and (equal (fq468-terminal-stream-rank seq end outs) (+ rank count))
                  (equal (fq468-projection-scratch-cell 256 watch captured end outs)
                         (if (and (<= rank watch) (< watch (+ rank count)))
                             (loghead 16 (nth watch values))
                           (fq468-projection-scratch-cell 256 watch captured k outs)))
                  (implies (and (< 0 count) (equal (+ rank count) 256))
                           (and (equal (fq468-projection-tile-pin 'phase shell end outs) 9)
                                (equal (fq468-projection-tile-pin 'stored-exponent captured end outs)
                                       (loghead 8 exponent)))))))
  :hints (("Goal"
           :induct (fq468-terminal-stream-window n k position watch values exponent
                                                seq datapath result shell hidden captured outs)
           :in-theory (disable fq468-terminal-stream-rank fq468-terminal-stream-clock
                               fq468-terminal-result-read-is-current fq468-terminal-result-take loghead nth))
          ("Subgoal *1/2"
           :use (fq468-terminal-stream-clock-keeps-the-read-and-writes-the-selected-lane
                 (:instance fq468-terminal-stream-window-stops-before-a-stage-16-clock
                            (n (1- n)) (k (+ 2 k))))))
  :rule-classes nil)

(defthm fq468-terminal-commit-stage-follows-all-256-shell-captures
  (let ((end (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (natp watch) (< watch 256)
                  (equal (fq468-projection-tile-pin 'phase seq k outs) 6)
                  (equal (fq468-projection-tile-pin 'stage seq k outs) 15)
                  (equal (fq468-projection-tile-pin 'stream-index seq k outs) 0)
                  (equal (fq468-projection-tile-pin 'stage seq end outs) 16)
                  (fq468-terminal-stream-window n k position watch values exponent
                                                seq datapath result shell hidden captured outs))
             (and (equal (fq468-terminal-result-count n k result outs) 256)
                  (equal (fq468-projection-scratch-cell 256 watch captured end outs)
                         (loghead 16 (nth watch values)))
                  (equal (fq468-projection-tile-pin 'phase shell end outs) 9)
                  (equal (fq468-projection-tile-pin 'stored-exponent captured end outs) (loghead 8 exponent)))))
  :hints (("Goal" :use (fq468-terminal-stream-retains-the-ordered-captured-words)
           :in-theory (e/d (fq468-terminal-stream-rank fq468-terminal-result-read-is-current)
                           (fq468-terminal-stream-window fq468-terminal-result-count loghead nth))
           :do-not-induct t))
  :rule-classes nil)
