(in-package "ACL2")
(include-book "rom-inputs" :dir :fit14-model-data
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "source-declarations"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "std/strings/hex" :dir :system)

; The staged files use one fixed-width hexadecimal word per line. Reject
; X/Z, empty lines, missing newline, malformed digits and out-of-range words.
(defun s260-parse-hex-image (chars width columns word digits words)
  (cond ((endp chars) (mv (zp digits) (reverse words)))
        ((eql (car chars) #\Newline)
         (if (and (equal digits columns) (unsigned-byte-p width word))
             (s260-parse-hex-image (cdr chars) width columns 0 0
                                   (cons (logext width word) words))
           (mv nil nil)))
        ((and (< (nfix digits) (nfix columns)) (str::hex-digit-char-p (car chars)))
         (s260-parse-hex-image
          (cdr chars) width columns (+ (* 16 (nfix word)) (str::hex-digit-char-value (car chars)))
          (1+ (nfix digits)) words))
        (t (mv nil nil))))

(defmacro s260-source-image (name file width columns count)
  `(make-event
    (let ((text (read-file-into-string ,file)))
      (mv-let (ok words)
        (s260-parse-hex-image (coerce text 'list) ,width ,columns 0 0 nil)
        (if (and (stringp text) ok (equal (len words) ,count))
            (value (list 'defconst ',name (list 'quote words)))
          (er soft 's260-source-image "Invalid contents or length in ~s0" ,file))))))

(s260-source-image *s260-source-weights* "weights.hex" 10 3 260032)
(s260-source-image *s260-source-cos*     "cos.hex"     16 4 512)
(s260-source-image *s260-source-sin*     "sin.hex"     16 4 512)
(s260-source-image *s260-source-exp*     "exp.hex"     32 8 4097)

; Traverse the reference tensor [layer][row][column] in source address order.
(defun s260-collect-matrix (rows acc)
  (if (endp rows) acc
    (s260-collect-matrix (cdr rows) (revappend (car rows) acc))))
(defun s260-collect-tensor (layers acc)
  (if (endp layers) acc
    (s260-collect-tensor (cdr layers) (s260-collect-matrix (car layers) acc))))
(defun s260-model-stream (roles rom acc)
  (if (endp roles) (reverse acc)
    (s260-model-stream (cdr roles) rom (s260-collect-tensor (tp-get (car roles) rom) acc))))
(defconst *s260-weight-order* '(:emb :an :wq :wk :wv :wo :fn :w1 :w2 :w3 :final))

(defthm stories260k-rtl-initialization-files-contain-the-trained-model
  (and (equal *s260-source-weights* (s260-model-stream *s260-weight-order* *s14-trained-rom* nil))
       (equal *s260-source-exp* (s260-model-stream '(:exp) *s14-trained-rom* nil))
       (equal *s260-source-cos* (s260-model-stream '(:cos) *s14-trained-rom* nil))
       (equal *s260-source-sin* (s260-model-stream '(:sin) *s14-trained-rom* nil)))
  :rule-classes nil)

; The source elaboration specializes one pROM with 64 256-bit parameters,
; each holding sixteen 16-bit words in ascending address order, low word first.
(defun s260-rotary-init-row (n words)
  (if (zp n) 0
    (logapp 16 (car words) (s260-rotary-init-row (1- n) (cdr words)))))
(defun s260-rotary-param-chars (remaining idx words)
  (if (zp remaining) nil
    (append (coerce "$INIT_RAM_" 'list)
            (list (char "0123456789ABCDEF" (loghead 4 (logtail 4 idx)))
                  (char "0123456789ABCDEF" (loghead 4 idx)))
            (coerce "=256'd" 'list)
            (explode-atom (s260-rotary-init-row 16 words) 10)
            (s260-rotary-param-chars (1- remaining) (1+ (nfix idx)) (nthcdr 16 words)))))

(defconst *s260-rtl-rotary-specialization*
  (let* ((insts (sv::module->insts sv::*pc-mod*))
         (index (position-equal "rotary_rom" (sv::modinstlist->instnames insts))))
    (and (natp index) (sv::modinst->modname (nth index insts)))))

(defthm stories260k-rtl-rotary-instance-initializers-match-all-trained-words
  (equal *s260-rtl-rotary-specialization*
         (coerce (append
                   (coerce "pROM$BIT_WIDTH=16$READ_MODE=1'd0$RESET_MODE=32'd1398361667" 'list)
                   (s260-rotary-param-chars 64 0
                     (s260-model-stream '(:cos :sin) *s14-trained-rom* nil)))
                 'string))
  :rule-classes nil)
