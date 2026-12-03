(in-package "ACL2")
(include-book "rom-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

; In the fitted design a 256-bit INIT_RAM row contributes one bit per W10
; plane, four bits per EXP plane, or a complete S16 word to the rotary table.
(defun s14-plane-word (planes offset width)
  (if (endp planes) 0
    (logapp width (logtail offset (car planes))
            (s14-plane-word (cdr planes) offset width))))
(defun s14-row-words (remaining offset width signed-width planes acc)
  (if (zp remaining) acc
    (let* ((raw (s14-plane-word planes offset width))
           (word (if (posp signed-width) (logext signed-width raw) raw)))
      (s14-row-words (1- remaining) (+ (nfix width) (nfix offset)) width signed-width
                     planes (cons word acc)))))
(defun s14-initial-words (rows row-size width signed-width acc)
  (if (endp rows) (reverse acc)
    (s14-initial-words (cdr rows) row-size width signed-width
                       (s14-row-words row-size 0 width signed-width (car rows) acc))))
(defun s14-cat-rows (rows acc)
  (if (endp rows) acc
    (s14-cat-rows (cdr rows) (revappend (car rows) acc))))
(defun s14-cat-layers (layers acc)
  (if (endp layers) acc
    (s14-cat-layers (cdr layers) (s14-cat-rows (car layers) acc))))
(defun s14-logical-words (types rom acc)
  (if (endp types) (reverse acc)
    (s14-logical-words (cdr types) rom (s14-cat-layers (tp-get (car types) rom) acc))))
(defconst *s14-trained-layout* '(:emb :an :wq :wk :wv :wo :fn :w1 :w2 :w3 :final))
(defun stories260k-fixed-rom () *s14-trained-rom*)
(defconst *s14-mapped-weight-words* (s14-initial-words *s14-weight-rows* 256 1 10 nil))
(defconst *s14-mapped-rotary-words* (s14-initial-words *s14-rotary-rows* 16 16 16 nil))
(defconst *s14-mapped-exp-words* (s14-initial-words *s14-exp-rows* 64 4 0 nil))
(defconst *s14-logical-weights* (s14-logical-words *s14-trained-layout* (stories260k-fixed-rom) nil))
(defconst *s14-logical-rotary* (s14-logical-words '(:cos :sin) (stories260k-fixed-rom) nil))
(defconst *s14-logical-exp* (s14-logical-words '(:exp) (stories260k-fixed-rom) nil))
(assert-event (and (equal (len *s14-weight-rows*) 1024)
                   (equal (len *s14-rotary-rows*) 64) (equal (len *s14-exp-rows*) 64)
                   (equal (len *s14-logical-weights*) 260032)
                   (equal (len *s14-logical-rotary*) 1024)
                   (equal (len *s14-logical-exp*) 4097)))
; The last physical W10 bank has unused padding. The exponential endpoint
; is a separate constant selected by its own registered decoder.
(defthm s14-all-mapped-initialization-words
 (and (equal (take 260032 *s14-mapped-weight-words*) *s14-logical-weights*)
      (equal *s14-mapped-rotary-words* *s14-logical-rotary*)
      (equal *s14-mapped-exp-words* (take 4096 *s14-logical-exp*))
      (equal (nth 4096 *s14-logical-exp*) 121))
 :rule-classes nil)
