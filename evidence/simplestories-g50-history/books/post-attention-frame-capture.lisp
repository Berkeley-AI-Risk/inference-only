(in-package "SV")

(include-book "post-attention-frame-store" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-post-frame-input-index (datapath k outs)
  (if (equal (fq468-projection-tile-pin 'input-done datapath k outs) 1)
      256
    (nfix (fq468-projection-tile-pin 'input-index datapath k outs))))

(defund fq468-post-frame-input-take (consumer k outs)
  (and (equal (fq468-projection-tile-pin 'input-valid consumer k outs) 1)
       (equal (fq468-projection-tile-pin 'input-ready consumer k outs) 1)))

(defund fq468-post-frame-pending (stage datapath k outs)
  (equal (fq468-projection-tile-pin
          (if (equal stage 10) 'hidden-read-valid 'rms-read-valid) datapath k outs)
         1))

; Post-RMS reads the hidden state. GATE and UP each start with their own
; cursor and read the same retained RMS scratch. The observation
; 'capture' is the service's actual RAM write, not an offer.
(defund fq468-post-frame-capture-clock (stage values exponent datapath ram consumer k outs)
  (let* ((next (+ 2 k))
         (post-rms (equal stage 10))
         (row (fq468-projection-tile-pin 'input-index datapath k outs))
         (done (equal (fq468-projection-tile-pin 'input-done datapath k outs) 1))
         (pending (fq468-post-frame-pending stage datapath k outs))
         (take (fq468-post-frame-input-take consumer k outs))
         (read (and (not pending) (not done))))
    (and (member-equal stage '(10 11 12))
         (equal (fq468-projection-tile-pin 'stage datapath k outs) stage)
         (equal (fq468-projection-tile-pin 'phase datapath k outs) (if post-rms 1 2))
         (equal (fq468-projection-tile-pin 'service-started datapath k outs) 1)
         (or post-rms (equal (fq468-projection-tile-pin 'normalizer-started datapath k outs) 1))
         (natp row) (< row 256)
         (equal (fq468-projection-tile-pin 'layer consumer k outs)
                (fq468-projection-tile-pin 'layer datapath k outs))
         (if post-rms
             (equal (fq468-projection-tile-pin 'norm-kind consumer k outs) 1)
           (equal (fq468-projection-tile-pin 'job consumer k outs) (- stage 7)))
         (equal (fq468-projection-tile-pin 'read ram k outs) (if read 1 0))
         (implies read
                  (and (equal (fq468-projection-tile-pin 'read-row ram k outs) row)
                       (equal (fq468-projection-scratch-cell 256 row ram k outs)
                              (loghead 16 (nth row values)))))
         (equal (fq468-projection-tile-pin 'read-word ram next outs)
                (if read (fq468-projection-scratch-cell 256 row ram k outs)
                  (fq468-projection-tile-pin 'read-word ram k outs)))
         (equal (fq468-projection-tile-pin 'stored-exponent ram k outs) (loghead 8 exponent))
         (equal (fq468-projection-tile-pin 'input-exponent consumer k outs)
                (fq468-projection-tile-pin 'stored-exponent ram k outs))
         (equal (fq468-projection-tile-pin 'input-valid consumer k outs)
                (if (and pending (not done)) 1 0))
         (implies take
                  (and (equal (fq468-projection-tile-pin 'capture consumer k outs) 1)
                       (equal (fq468-projection-tile-pin 'input-row consumer k outs) row)
                       (equal (fq468-projection-tile-pin 'input-word consumer k outs)
                              (fq468-projection-tile-pin 'read-word ram k outs))
                       (equal (fq468-projection-tile-pin 'input-last consumer k outs)
                              (if (equal row 255) 1 0))))
         (equal (fq468-post-frame-pending stage datapath next outs)
                (and (not take) (or pending read)))
         (equal (fq468-projection-tile-pin 'input-index datapath next outs)
                (if (and take (< row 255)) (+ 1 row) row))
         (equal (fq468-projection-tile-pin 'input-done datapath next outs)
                (if (or done (and take (equal row 255))) 1 0)))))

(defun fq468-post-frame-capture-window (n k stage values exponent datapath ram consumer outs)
  (if (zp n)
      t
    (and (fq468-post-frame-capture-clock stage values exponent datapath ram consumer k outs)
         (fq468-post-frame-capture-window (1- n) (+ 2 k) stage values exponent datapath ram consumer outs))))

(defund fq468-post-frame-pending-word (stage values datapath ram k outs)
  (implies (fq468-post-frame-pending stage datapath k outs)
           (equal (fq468-projection-tile-pin 'read-word ram k outs)
                  (loghead 16 (nth (fq468-projection-tile-pin 'input-index datapath k outs) values)))))

(defund fq468-post-frame-input-record (consumer k outs)
  (list (fq468-projection-tile-pin 'input-row consumer k outs)
        (fq468-projection-tile-pin 'input-word consumer k outs)
        (fq468-projection-tile-pin 'input-exponent consumer k outs)
        (fq468-projection-tile-pin 'input-last consumer k outs)))

(defun fq468-post-frame-input-records (n k consumer outs)
  (if (zp n)
      nil
    (let ((tail (fq468-post-frame-input-records (1- n) (+ 2 k) consumer outs)))
      (if (fq468-post-frame-input-take consumer k outs)
          (cons (fq468-post-frame-input-record consumer k outs) tail)
        tail))))

(defun fq468-post-frame-reference-records (count row values exponent)
  (if (zp count)
      nil
    (cons (list row (loghead 16 (nth row values)) (loghead 8 exponent) (if (equal row 255) 1 0))
          (fq468-post-frame-reference-records (1- count) (+ 1 row) values exponent))))

(local
 (defthm fq468-post-frame-capture-clock-retains-the-pending-row
   (let ((row (fq468-post-frame-input-index datapath k outs))
         (take (fq468-post-frame-input-take consumer k outs)))
     (implies (and (fq468-post-frame-capture-clock stage values exponent datapath ram consumer k outs)
                   (fq468-post-frame-pending-word stage values datapath ram k outs))
              (and (fq468-post-frame-pending-word stage values datapath ram (+ 2 k) outs)
                   (equal (fq468-post-frame-input-index datapath (+ 2 k) outs)
                          (+ row (if take 1 0)))
                   (implies take
                            (equal (fq468-post-frame-input-record consumer k outs)
                                   (list row (loghead 16 (nth row values))
                                         (loghead 8 exponent) (if (equal row 255) 1 0)))))))
   :hints (("Goal"
            :in-theory (e/d (fq468-post-frame-capture-clock fq468-post-frame-pending-word
                             fq468-post-frame-input-index fq468-post-frame-input-record
                             fq468-post-frame-input-take)
                            (fq468-post-frame-pending nth loghead))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-post-frame-captures-retain-the-ordered-inputs
  (let ((row (fq468-post-frame-input-index datapath k outs))
        (records (fq468-post-frame-input-records n k consumer outs)))
    (implies (and (natp n) (natp k)
                  (fq468-post-frame-capture-window n k stage values exponent datapath ram consumer outs)
                  (fq468-post-frame-pending-word stage values datapath ram k outs))
             (and (equal (fq468-post-frame-input-index datapath (+ k (* 2 n)) outs)
                         (+ row (len records)))
                  (equal records (fq468-post-frame-reference-records (len records) row values exponent)))))
  :hints (("Goal"
           :induct (fq468-post-frame-capture-window n k stage values exponent datapath ram consumer outs)
           :in-theory (disable fq468-post-frame-capture-clock fq468-post-frame-input-index
                               fq468-post-frame-pending-word fq468-post-frame-input-record nth loghead))
          ("Subgoal *1/2" :use (fq468-post-frame-capture-clock-retains-the-pending-row)))
  :rule-classes nil)

(defthm fq468-post-frame-completion-captures-all-256-retained-words
  (let ((records (fq468-post-frame-input-records n k consumer outs)))
    (implies (and (natp n) (natp k)
                  (not (fq468-post-frame-pending stage datapath k outs))
                  (equal (fq468-post-frame-input-index datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath (+ k (* 2 n)) outs) 1)
                  (fq468-post-frame-capture-window n k stage values exponent datapath ram consumer outs))
             (and (equal (len records) 256)
                  (equal records (fq468-post-frame-reference-records 256 0 values exponent)))))
  :hints (("Goal" :use (fq468-post-frame-captures-retain-the-ordered-inputs)
           :in-theory (e/d (fq468-post-frame-input-index fq468-post-frame-pending-word)
                           (fq468-post-frame-capture-window fq468-post-frame-pending
                            fq468-post-frame-input-records fq468-post-frame-reference-records))
           :do-not-induct t))
  :rule-classes nil)
