(in-package "ACL2")
(include-book "rom-inputs" :dir :fit14-model-data
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "std/strings/hex" :dir :system)

; Fit03 retains the fitted fit14 model image formats. Use the same
; source-file decoder and reference tensor traversal on the fit03 files.
; The staged files use one fixed-width hexadecimal word per line. Reject
; X/Z, empty lines, missing newline, malformed digits and out-of-range words.
(defun s03-parse-hex-image (chars width columns word digits words)
  (cond ((endp chars) (mv (zp digits) (reverse words)))
        ((eql (car chars) #\Newline)
         (if (and (equal digits columns) (unsigned-byte-p width word))
             (s03-parse-hex-image (cdr chars) width columns 0 0
                                   (cons (logext width word) words))
           (mv nil nil)))
        ((and (< (nfix digits) (nfix columns)) (str::hex-digit-char-p (car chars)))
         (s03-parse-hex-image
          (cdr chars) width columns (+ (* 16 (nfix word)) (str::hex-digit-char-value (car chars)))
          (1+ (nfix digits)) words))
        (t (mv nil nil))))

(defmacro s03-source-image (name file width columns count)
  `(make-event
    (let ((text (read-file-into-string ,file)))
      (mv-let (ok words)
        (s03-parse-hex-image (coerce text 'list) ,width ,columns 0 0 nil)
        (if (and (stringp text) ok (equal (len words) ,count))
            (value (list 'defconst ',name (list 'quote words)))
          (er soft 's03-source-image "Invalid contents or length in ~s0" ,file))))))

(s03-source-image *s03-source-weights* "weights.hex" 10 3 260032)
(s03-source-image *s03-source-cos*     "cos.hex"     16 4 512)
(s03-source-image *s03-source-sin*     "sin.hex"     16 4 512)
(s03-source-image *s03-source-exp*     "exp.hex"     32 8 4097)

; Traverse the reference tensor [layer][row][column] in source address order.
(defun s03-collect-matrix (rows acc)
  (if (endp rows) acc
    (s03-collect-matrix (cdr rows) (revappend (car rows) acc))))
(defun s03-collect-tensor (layers acc)
  (if (endp layers) acc
    (s03-collect-tensor (cdr layers) (s03-collect-matrix (car layers) acc))))
(defun s03-model-stream (roles rom acc)
  (if (endp roles) (reverse acc)
    (s03-model-stream (cdr roles) rom (s03-collect-tensor (tp-get (car roles) rom) acc))))
(defconst *s03-weight-order* '(:emb :an :wq :wk :wv :wo :fn :w1 :w2 :w3 :final))

(defthm stories260k-fit03-source-common-images-contain-the-trained-model
  (and (equal *s03-source-weights* (s03-model-stream *s03-weight-order* *s14-trained-rom* nil))
       (equal *s03-source-exp* (s03-model-stream '(:exp) *s14-trained-rom* nil))
       (equal *s03-source-cos* (s03-model-stream '(:cos) *s14-trained-rom* nil))
       (equal *s03-source-sin* (s03-model-stream '(:sin) *s14-trained-rom* nil)))
  :rule-classes nil)
