(in-package "SV")

(include-book "attention-score-dot" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "attention-score-exp-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "attention-exp-lut-image" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-attention-reference-pair-offset (head scan position)
  (+ scan (if (< head 2) 0 (+ 1 position))))

(defun fq468-attention-reference-dot-rows (count head scan position keys vectors)
  (if (zp count)
      (cons nil nil)
    (let* ((key (nth (fq468-attention-reference-pair-offset head scan position) keys))
           (score (fq468-attention-score-prefix-dot 8 (nth head vectors) (third key)))
           (exponent (logext 8 (fourth key)))
           (tail (fq468-attention-reference-dot-rows (1- count) head (+ 1 scan) position keys vectors)))
      (cons (cons score (car tail)) (cons exponent (cdr tail))))))

(defun fq468-attention-reference-score-words (values exponents code)
  (if (endp values)
      nil
    (cons (loghead 16 (acl2::ssv-rne-shift (car values) (- (logext 8 code) (car exponents))))
          (fq468-attention-reference-score-words (cdr values) (cdr exponents) code))))

(defun fq468-attention-reference-score-maximum (words firstp maximum)
  (if (endp words)
      maximum
    (fq468-attention-reference-score-maximum
     (cdr words) nil
     (if (or firstp (> (logext 16 (car words)) (logext 16 maximum)))
         (car words)
       maximum))))

(defun fq468-attention-reference-score-exp-terms (words maximum code)
  (if (endp words)
      nil
    (cons (fq468-attention-exp-table-word (fq468-attention-score-exp-index (car words) maximum code))
          (fq468-attention-reference-score-exp-terms (cdr words) maximum code))))

(defund fq468-attention-reference-head-terms (values exponents)
  (let* ((code (loghead 8 (acl2::ssv-select-exponent values exponents)))
         (words (fq468-attention-reference-score-words values exponents code))
         (maximum (fq468-attention-reference-score-maximum words t 0)))
    (fq468-attention-reference-score-exp-terms words maximum code)))

(defund fq468-attention-reference-terms-from-query-and-keys (entries head position vectors)
  (let ((rows (fq468-attention-reference-dot-rows (+ 1 position) head 0 position entries vectors)))
    (fq468-attention-reference-head-terms (car rows) (cdr rows))))

(defund fq468-attention-reference-term-lists (entries position vectors)
  (list (fq468-attention-reference-terms-from-query-and-keys entries 0 position vectors)
        (fq468-attention-reference-terms-from-query-and-keys entries 1 position vectors)
        (fq468-attention-reference-terms-from-query-and-keys entries 2 position vectors)
        (fq468-attention-reference-terms-from-query-and-keys entries 3 position vectors)))
