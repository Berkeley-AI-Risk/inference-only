(in-package "SV")

(include-book "residual-lane-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun fq468-residual-reference-records (count row hidden branch hidden-exp branch-exp)
  (if (zp count)
      nil
    (cons (list row (fq468-residual-raw (nth row hidden) (nth row branch) hidden-exp branch-exp)
                (max hidden-exp branch-exp) (if (equal row 255) 1 0))
          (fq468-residual-reference-records (1- count) (+ 1 row) hidden branch hidden-exp branch-exp))))

(defun fq468-residual-record-scalars (records)
  (if (endp records)
      nil
    (cons (cons (cadar records) (caddar records))
          (fq468-residual-record-scalars (cdr records)))))

(defund fq468-residual-reference-hidden-result (hidden branch hidden-exp branch-exp)
  (let* ((records (fq468-residual-reference-records 256 0 hidden branch hidden-exp branch-exp))
         (scalars (fq468-residual-record-scalars records)))
    (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars))))
