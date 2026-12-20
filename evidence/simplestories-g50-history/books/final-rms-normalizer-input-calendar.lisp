(in-package "SV")

(include-book "final-rms-normalizer-physical-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-final-rms-normalizer-takes-input (k outs)
  (and (equal (qfn-h-inv-at k outs) 1)
       (equal (qfn-o-inrdy-at k outs) 1)))

(defun fq468-final-rms-normalizer-input-calendar (clocks k outs)
  (if (zp clocks)
      nil
    (let ((remaining (fq468-final-rms-normalizer-input-calendar (1- clocks) (+ 2 k) outs)))
      (if (fq468-final-rms-normalizer-takes-input k outs)
          (cons k remaining)
        remaining))))

(defun fq468-final-rms-normalizer-input-words (calendar outs)
  (if (endp calendar)
      nil
    (cons (logext 50 (qfn-h-inraw-at (car calendar) outs))
          (fq468-final-rms-normalizer-input-words (cdr calendar) outs))))

(defun fq468-final-rms-normalizer-input-exponents (calendar outs)
  (if (endp calendar)
      nil
    (cons (logext 8 (qfn-h-inexp-at (car calendar) outs))
          (fq468-final-rms-normalizer-input-exponents (cdr calendar) outs))))

(defun fq468-final-rms-normalizer-capture-window (clocks k outs)
  (if (zp clocks)
      t
    (and (equal (qfn-i-reset-n-at k outs) 1)
         (equal (qfn-h-clear-at k outs) 0)
         (not (and (equal (qfn-h-startv-at k outs) 1)
                   (equal (qfn-o-startrdy-at k outs) 1)))
         (not (and (equal (qfn-o-resv-at k outs) 1)
                   (equal (qfn-h-resrdy-at k outs) 1)))
         (fq468-final-rms-normalizer-capture-window (1- clocks) (+ 2 k) outs))))

(defthm fq468-final-rms-normalizer-input-calendar-gives-the-complete-accepted-raw-frame
  (let* ((calendar (fq468-final-rms-normalizer-input-calendar clocks k outs))
         (final (fq468-final-rms-raw-frame clocks k history outs)))
    (implies (and (fq468-final-rms-normalizer-capture-window clocks k outs)
                  (true-listp (first history)) (true-listp (second history)))
             (and (equal (first final)
                         (append (first history) (fq468-final-rms-normalizer-input-words calendar outs)))
                  (equal (second final)
                         (append (second history) (fq468-final-rms-normalizer-input-exponents calendar outs)))
                  (equal (third final) (third history)))))
  :hints (("Goal" :induct (fq468-final-rms-raw-frame clocks k history outs)
           :in-theory (e/d (fq468-final-rms-raw-frame fq468-final-rms-raw-frame-edge
                            fq468-final-rms-normalizer-capture-window fq468-final-rms-normalizer-takes-input
                            fq468-final-rms-normalizer-input-calendar fq468-final-rms-normalizer-input-words
                            fq468-final-rms-normalizer-input-exponents)
                           (qfn-h-inv-at qfn-o-inrdy-at qfn-h-inraw-at qfn-h-inexp-at
                            qfn-i-reset-n-at qfn-h-clear-at qfn-h-startv-at qfn-o-startrdy-at
                            qfn-o-resv-at qfn-h-resrdy-at logext))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)
