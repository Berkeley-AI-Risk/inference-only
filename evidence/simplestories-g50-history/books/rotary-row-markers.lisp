(in-package "SV")

(defund fq468-rotary-stage-heads (stage)
  (if (equal stage 4) 4 2))

(defun fq468-rotary-expected-markers (count row total)
  (if (zp count)
      nil
    (cons (list row (if (equal row (1- total)) 1 0))
          (fq468-rotary-expected-markers (1- count) (+ 1 row) total))))
