(in-package "ACL2")
(include-book "rom-inputs" :dir :fit14-model-data
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "source-startup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "std/strings/hex" :dir :system)

(defun s03-parse-sampling-image (chars word digits words)
  (cond ((endp chars) (mv (zp digits) (reverse words)))
        ((eql (car chars) #\Newline)
         (if (and (equal digits 8) (unsigned-byte-p 31 word))
             (s03-parse-sampling-image (cdr chars) 0 0 (cons word words))
           (mv nil nil)))
        ((and (< (nfix digits) 8) (str::hex-digit-char-p (car chars)))
         (s03-parse-sampling-image
          (cdr chars) (+ (* 16 (nfix word)) (str::hex-digit-char-value (car chars)))
          (1+ (nfix digits)) words))
        (t (mv nil nil))))

(make-event
 (let ((text (read-file-into-string "sample-exp.hex")))
   (mv-let (valid words) (s03-parse-sampling-image (coerce text 'list) 0 0 nil)
     (if (and (stringp text) valid (equal (len words) 4096))
         (value `(defconst *s03-source-sampling-image* ',words))
       (er soft 's03-source-sampling-image "Expected 4096 eight-digit Q30 entries.")))))

(defthm stories260k-fit03-source-sampling-image-matches-the-reference
  (and (equal *s03-source-sampling-image*
              (take 4096 (caar (tp-get :exp *s14-trained-rom*))))
       (equal (car *s03-source-sampling-image*) (expt 2 30)))
  :rule-classes nil)

; VL flattens the ascending unpacked dimension [0:4095] with address zero
; at the high end, so the most recently appended word is at the low end.
(defun s03-pack-ascending-words (words width packed)
  (if (endp words) (ifix packed)
    (s03-pack-ascending-words (cdr words) width (logapp width (car words) packed))))

(defconst *s03-packed-sampling-image*
  (s03-pack-ascending-words *s03-source-sampling-image* 32 0))
