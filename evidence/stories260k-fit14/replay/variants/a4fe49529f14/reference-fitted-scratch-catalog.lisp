; Widths of the ordinary scratch cells and their fitted observer ports.
(in-package "ACL2")

(include-book "scratch-layout-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "event-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defun m5d-scratch-catalog-types (layout lanes)
  (if (endp layout) nil
    (let* ((row (car layout))
           (bank (car row))
           (lane (assoc-eq bank lanes)))
      (cons (list bank (cadddr row) (nth 8 lane) (len (nth 6 lane)) (len (nth 7 lane)))
            (m5d-scratch-catalog-types (cdr layout) lanes)))))

(defconst *m5d-scratch-catalog-types*
  (m5d-scratch-catalog-types *s14-scratch-layout* *s14-native-event-lanes*))

(assert-event
 (equal *m5d-scratch-catalog-types*
   '((:x 16 1 16 16) (:n 16 1 16 16)
     (:q 40 1 40 40) (:k 40 1 40 40) (:v 40 1 40 40) (:out 40 1 40 40)
     (:score 40 1 40 40) (:prob 32 1 32 32) (:max 48 1 48 48) (:sum 40 1 40 40)
     (:att 56 1 56 56) (:gate 40 1 40 40) (:up 40 1 40 40) (:logit 40 1 40 40))))

(defund m5d-scratch-type (bank)
  (assoc-eq bank *m5d-scratch-catalog-types*))

(defund m5d-scratch-value-fits (bank value)
  (let ((type (m5d-scratch-type bank)))
    (or (not type)
        (if (equal (caddr type) 0)
            (unsigned-byte-p (cadr type) value)
          (signed-byte-p (cadr type) value)))))

(defthmd m5d-scratch-types-match-all-fitted-layout-and-observer-rows
  (let ((type (m5d-scratch-type bank))
        (layout (assoc-eq bank *s14-scratch-layout*))
        (lane (assoc-eq bank *s14-native-event-lanes*)))
    (and (iff type layout)
         (implies layout
           (and (equal (cadr type) (cadddr layout))
                (equal (caddr type) (nth 8 lane))
                (equal (len (nth 6 lane)) (cadddr layout))
                (equal (len (nth 7 lane)) (cadddr layout))
                (equal (nth 8 lane) 1)))))
  :hints (("Goal"
    :in-theory (union-theories '(assoc-equal m5d-scratch-type (:e m5d-scratch-type) nth len
                        (:e nth) (:e len) (:e consp) (:e equal) car-cons cdr-cons)
                     (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
