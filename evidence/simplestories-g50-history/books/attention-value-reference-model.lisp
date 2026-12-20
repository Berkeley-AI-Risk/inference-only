(in-package "SV")

(include-book "attention-value-alignment-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "attention-weighted-value" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))

(defun fq468-attention-value-column-from-visits (visits group lane)
  (if (endp visits)
      nil
    (let ((visit (car visits)))
      (cons (fq468-attention-value-aligned-model-lane
             (third visit) (fourth visit) (fifth visit) (* 8 group) lane)
            (fq468-attention-value-column-from-visits (cdr visits) group lane)))))

(defun fq468-attention-output-columns-from-visits (remaining lane group visits)
  (if (zp remaining)
      nil
    (cons (fq468-attention-value-column-from-visits visits group lane)
          (fq468-attention-output-columns-from-visits (1- remaining) (+ 1 lane) group visits))))

(defun fq468-attention-output-groups-from-visits (remaining group visits)
  (if (zp remaining)
      nil
    (cons (fq468-attention-output-columns-from-visits 8 0 group visits)
          (fq468-attention-output-groups-from-visits (1- remaining) (+ 1 group) visits))))

; The reference uses only the value payload and target exponent.  Visit
; scheduling is irrelevant to the subsequent arithmetic.
(defun fq468-attention-reference-value-visits (payloads exponent)
  (if (endp payloads)
      nil
    (cons (list nil nil (first (car payloads)) (second (car payloads)) exponent)
          (fq468-attention-reference-value-visits (cdr payloads) exponent))))

(defund fq468-attention-value-output (terms values)
  (acl2::ssv-rne-div (fq468-attention-weighted-value-prefix (len terms) terms values) 32767))

(defund fq468-attention-value-output-element-model-word (element heads)
  (let* ((record (nth (logtail 6 element) heads))
         (terms (first record))
         (columns (nth (loghead 3 (logtail 3 element)) (second record))))
    (fq468-attention-value-output terms (nth (loghead 3 element) columns))))

(defun fq468-attention-output-indexed-value-frame (holds element heads)
  (if (endp holds)
      nil
    (cons (fq468-attention-value-output-element-model-word element heads)
          (fq468-attention-output-indexed-value-frame (cdr holds) (+ 1 element) heads))))

(defund fq468-attention-output-select-exponent (element exp0 exp1)
  (logext 8 (if (logbitp 7 element) exp1 exp0)))

(defun fq468-attention-output-select-exponents (values element exp0 exp1)
  (if (endp values)
      nil
    (cons (fq468-attention-output-select-exponent element exp0 exp1)
          (fq468-attention-output-select-exponents (cdr values) (+ 1 element) exp0 exp1))))

(defun fq468-attention-reference-output-heads (count head terms first-groups second-groups)
  (if (zp count)
      nil
    (cons (list (nth head terms) (if (< head 2) first-groups second-groups))
          (fq468-attention-reference-output-heads (1- count) (+ 1 head) terms first-groups second-groups))))

(defund fq468-attention-reference-normalized-output (terms first-payloads second-payloads exp0 exp1)
  (let* ((first-groups (fq468-attention-output-groups-from-visits
                       8 0 (fq468-attention-reference-value-visits first-payloads exp0)))
         (second-groups (fq468-attention-output-groups-from-visits
                        8 0 (fq468-attention-reference-value-visits second-payloads exp1)))
         (heads (fq468-attention-reference-output-heads 4 0 terms first-groups second-groups))
         (values (fq468-attention-output-indexed-value-frame (acl2::repeat 256 0) 0 heads))
         (exponents (fq468-attention-output-select-exponents values 0 exp0 exp1))
         (exponent (acl2::ssv-select-exponent values exponents)))
    (cons (loghead 8 exponent) (acl2::ssv-mantissas values exponents exponent))))
