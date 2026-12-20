(in-package "SV")

(include-book "projection-normalizer-absolute" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

; Each entry records its leading quiet clocks, EMIT clocks, real lane
; count, model weight stripes, and model metadata. The next entry starts
; on the current group's DONE sample.
(defund fq468-projection-frame-group-clocks (group)
  (+ (nfix (first group)) (nfix (second group))))

(defun fq468-projection-frame-clocks (groups)
  (if (endp groups)
      0
    (+ (fq468-projection-frame-group-clocks (car groups))
       (fq468-projection-frame-clocks (cdr groups)))))

(defund fq468-projection-frame-model-group (group base total xs input-exp)
  (fq468-projection-label-job-rows
   (fq468-projection-model-row-records
    (fq468-projection-emit-row-prefix (third group)) xs (fourth group) (fifth group) input-exp)
   base total))

(defun fq468-projection-frame-model-rows (groups base total xs input-exp)
  (if (endp groups)
      nil
    (append (fq468-projection-frame-model-group (car groups) base total xs input-exp)
            (fq468-projection-frame-model-rows (cdr groups) (+ base (caddar groups)) total xs input-exp))))
