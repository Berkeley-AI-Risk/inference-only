(in-package "ACL2")
(include-book "native-rom" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun s14-signed-rom-row-p (width row)
 (if (endp row) t (and (signed-byte-p width (car row)) (s14-signed-rom-row-p width (cdr row)))))
(defun s14-signed-rom-matrix-p (width matrix)
 (if (endp matrix) t
   (and (s14-signed-rom-row-p width (car matrix)) (s14-signed-rom-matrix-p width (cdr matrix)))))
(defun s14-signed-rom-tensor-p (width tensor)
 (if (endp tensor) t
   (and (s14-signed-rom-matrix-p width (car tensor)) (s14-signed-rom-tensor-p width (cdr tensor)))))
(defun s14-model-roles-signed-p (keys rom width)
 (if (endp keys) t
   (and (s14-signed-rom-tensor-p width (tp-get (car keys) rom))
        (s14-model-roles-signed-p (cdr keys) rom width))))
(defun s14-positive-exp-row-p (row)
 (if (endp row) t
   (and (posp (car row)) (<= (car row) 1073741824) (s14-positive-exp-row-p (cdr row)))))
(defun s14-selected-exp-table (rom) (car (car (tp-get :exp rom))))

; Evaluate these predicates on the same fixed object whose plane-by-plane
; initialization equality is certified in native-rom.
(defthmd s14-fixed-contents-have-the-model-lane-domains
 (and (s14-model-roles-signed-p *s14-trained-layout* (stories260k-fixed-rom) 10)
      (s14-model-roles-signed-p '(:cos :sin) (stories260k-fixed-rom) 16)
      (equal (len (s14-selected-exp-table (stories260k-fixed-rom))) 4097)
      (s14-positive-exp-row-p (s14-selected-exp-table (stories260k-fixed-rom)))))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-get)))
(local (defthm s14-selected-signed-word
 (implies (and (posp width) (s14-signed-rom-row-p width row))
          (signed-byte-p width (ifix (nth i row))))
 :hints (("Goal" :induct (nth i row) :in-theory (enable nth s14-signed-rom-row-p signed-byte-p integer-range-p)))))
(local (defthm s14-selected-signed-row
 (implies (s14-signed-rom-matrix-p width matrix)
          (s14-signed-rom-row-p width (nth r matrix)))
 :hints (("Goal" :induct (nth r matrix) :in-theory (enable nth s14-signed-rom-matrix-p s14-signed-rom-row-p)))))
(local (defthm s14-selected-signed-matrix
 (implies (s14-signed-rom-tensor-p width tensor)
          (s14-signed-rom-matrix-p width (nth ell tensor)))
 :hints (("Goal" :induct (nth ell tensor) :in-theory (enable nth s14-signed-rom-tensor-p s14-signed-rom-matrix-p)))))
(local (defthmd s14-selected-rom-role
 (implies (and (member-equal w keys) (s14-model-roles-signed-p keys rom width))
          (s14-signed-rom-tensor-p width (tp-get w rom)))
 :hints (("Goal" :induct (s14-model-roles-signed-p keys rom width)
          :in-theory (e/d (s14-model-roles-signed-p member-equal) (s14-signed-rom-tensor-p))))))
(defthmd s14-read-any-signed-model-tensor
 (implies (and (posp width) (s14-signed-rom-tensor-p width (tp-get w rom)))
   (signed-byte-p width (tp-read (list :rom w ell r j) ram rom tape)))
 :hints (("Goal" :in-theory (e/d (tp-read) (s14-signed-rom-tensor-p s14-signed-rom-matrix-p
                        s14-signed-rom-row-p signed-byte-p nth ifix)) :do-not-induct t)))
(defthm s14-m1-fixed-weight-and-rotary-read-have-their-signed-widths
 (let ((v (tp-read (list :rom w ell r j) ram (stories260k-fixed-rom) tape)))
  (and (implies (member-equal w *s14-trained-layout*) (signed-byte-p 10 v))
       (implies (member-equal w '(:cos :sin)) (signed-byte-p 16 v))))
 :hints (("Goal" :use (s14-fixed-contents-have-the-model-lane-domains
            (:instance s14-selected-rom-role (keys *s14-trained-layout*) (width 10) (rom (stories260k-fixed-rom)))
            (:instance s14-selected-rom-role (keys '(:cos :sin)) (width 16) (rom (stories260k-fixed-rom)))
            (:instance s14-read-any-signed-model-tensor (width 10) (rom (stories260k-fixed-rom)))
            (:instance s14-read-any-signed-model-tensor (width 16) (rom (stories260k-fixed-rom))))
          :in-theory (union-theories '((:e posp)) (theory 'minimal-theory)) :do-not-induct t))
 :rule-classes nil)
(local (defthmd s14-member-of-positive-exp-table
 (implies (and (s14-positive-exp-row-p row) (natp i) (< i (len row)))
  (and (posp (nth i row)) (<= (nth i row) 1073741824)))
 :hints (("Goal" :induct (nth i row) :in-theory (enable nth s14-positive-exp-row-p len)))))
(defthm s14-m1-fixed-exp-read-is-positive-at-every-legal-index
 (implies (and (natp i) (<= i 4096))
  (let ((v (tp-read (list :rom :exp 0 0 i) ram (stories260k-fixed-rom) tape)))
    (and (posp v) (<= v 1073741824) (unsigned-byte-p 31 v))))
 :hints (("Goal" :use (s14-fixed-contents-have-the-model-lane-domains
               (:instance s14-member-of-positive-exp-table
                           (row (s14-selected-exp-table (stories260k-fixed-rom)))))
   :in-theory (e/d (tp-read s14-selected-exp-table posp unsigned-byte-p integer-range-p)
               (stories260k-fixed-rom (:e stories260k-fixed-rom) s14-model-roles-signed-p s14-positive-exp-row-p))
   :do-not-induct t)) :rule-classes nil)
