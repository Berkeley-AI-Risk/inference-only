(in-package "SV")

(include-book "projection-activation-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-row-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

; Both operands use the same clock from the admission calendar.
(defun fq468-projection-group-operand-lists (records epoch map outs)
  (if (endp records)
      (cons nil nil)
    (let* ((k (fq468-after-clocks (caar records) epoch))
           (rest (fq468-projection-group-operand-lists (cdr records) epoch map outs)))
      (cons (cons (logext 16 (fq468-frame-buffer-pin map 'saved-word-seen k outs)) (car rest))
            (cons (fq468-frame-buffer-pin map 'weight-word-seen k outs) (cdr rest))))))

; Weight provenance for the group records will be supplied by the authenticated
; word return and width adapter at this consumer port. This predicate checks
; the ordinal even when the same bits happen to appear in different columns.
(defun fq468-projection-group-matches-stripes (records column group packed epoch map outs)
  (if (endp records)
      (equal column 256)
    (let ((k (fq468-after-clocks (caar records) epoch)))
      (and (natp column) (< column 256) (equal (cadar records) column)
           (equal (fq468-frame-buffer-pin map 'group k outs) group)
           (equal (fq468-frame-buffer-pin map 'weight-word-seen k outs)
                  (acl2::ssv-stripe packed column))
           (fq468-projection-group-matches-stripes (cdr records) (+ 1 column) group packed epoch map outs)))))

(local (defthm fq468-projection-decodes-a-signed-frame-coordinate
  (implies (and (natp column) (< column (len frame)) (fq468-projection-a16-list-p frame))
           (equal (logext 16 (loghead 16 (nth column frame))) (nth column frame)))
  :hints (("Goal" :induct (nth column frame)
           :in-theory (e/d (nth fq468-projection-a16-list-p) (logext loghead))))))

(local (defthm fq468-projection-next-frame-suffix
  (implies (and (natp column) (< column (len frame)))
           (equal (nthcdr column frame) (cons (nth column frame) (nthcdr (+ 1 column) frame))))
  :hints (("Goal" :induct (nth column frame) :in-theory (enable nth nthcdr)))))

(local (defthm fq468-projection-frame-suffix-at-end-is-empty
  (implies (and (equal column (len frame)) (fq468-projection-a16-list-p frame))
           (equal (nthcdr column frame) nil))
  :hints (("Goal" :induct (nthcdr column frame) :in-theory (enable nthcdr)))))

(defthm fq468-projection-ordered-group-admissions-supply-both-model-operands
  (implies (and (equal (len frame) 256) (fq468-projection-a16-list-p frame)
                (fq468-projection-admissions-use-model-words records epoch map frame outs)
                (fq468-projection-group-matches-stripes records column group packed epoch map outs))
           (equal (fq468-projection-group-operand-lists records epoch map outs)
                  (cons (nthcdr column frame) (acl2::ssv-stripes-from packed column))))
  :hints (("Goal"
           :induct (fq468-projection-group-matches-stripes records column group packed epoch map outs)
           :in-theory (e/d (fq468-projection-group-operand-lists fq468-projection-group-matches-stripes
                            fq468-projection-admissions-use-model-words acl2::ssv-stripes-from)
                            (fq468-projection-a16-list-p fq468-frame-buffer-pin fq468-after-clocks
                             acl2::ssv-stripe nth nthcdr logext loghead fq468-projection-next-frame-suffix))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-projection-next-frame-suffix :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-accepted-group-operands-supply-the-model-raw-row
  (let* ((values (fq468-projection-group-operand-lists records epoch map outs))
         (stripes (acl2::ssv-stripes-from packed 0))
         (meta-multiplier (acl2::ssv-meta-multiplier meta row))
         (source-exp (+ input-exp (acl2::ssv-meta-exponent meta row) -15)))
    (implies (and (equal (len frame) 256) (fq468-projection-a16-list-p frame)
                  (unsigned-byte-p 6 row) (signed-byte-p 8 source-exp)
                  (fq468-projection-admissions-use-model-words records epoch map frame outs)
                  (fq468-projection-group-matches-stripes records 0 group packed epoch map outs))
             (equal (cons (fq468-projection-postscale
                           (fq468-projection-commit-row (car values) (cdr values) row stale t) meta-multiplier)
                          (logext 8 source-exp))
                    (cons (nth row (acl2::ssv-group-values frame stripes meta 0))
                          (nth row (acl2::ssv-group-exponents input-exp meta 0))))))
  :hints (("Goal"
           :use ((:instance fq468-projection-ordered-group-admissions-supply-both-model-operands (column 0))
                 (:instance fq468-projection-full-row-commits-and-scale-supply-the-model-raw-record
                   (xs frame) (stripes (acl2::ssv-stripes-from packed 0))))
           :in-theory (disable fq468-projection-group-operand-lists fq468-projection-group-matches-stripes
                               fq468-projection-a16-list-p fq468-projection-admissions-use-model-words
                               fq468-projection-commit-row fq468-projection-postscale logext
                               acl2::ssv-stripes-from acl2::ssv-group-values acl2::ssv-group-exponents
                               acl2::ssv-meta-multiplier acl2::ssv-meta-exponent nth)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-first-step-projection-group-arithmetic-uses-the-rms-frame-and-model-image
  (let* ((start (fq468-after-clocks age epoch))
         (records (fq468-projection-activation-admissions clocks map start age outs))
         (rms (acl2::ssv-rms-norm (acl2::ssv-embedding token image) image))
         (frame (cdr rms))
         (packed (acl2::ssv-region image weight-base 640))
         (meta (acl2::ssv-region image meta-base 8))
         (operands (fq468-projection-group-operand-lists records epoch map outs))
         (exponent (+ (car rms) (acl2::ssv-meta-exponent meta row) -15)))
    (implies (and (natp clocks) (natp age) (natp epoch) (unsigned-byte-p 6 row)
                  (equal (len frame) 256) (fq468-projection-a16-list-p frame)
                  (signed-byte-p 8 exponent)
                  (fq468-projection-activation-latch-matches-column age epoch map outs)
                  (fq468-projection-activation-schedule-window clocks map start t outs)
                  (fq468-projection-admissions-have-loaded-columns records epoch map frame outs)
                  (fq468-projection-group-matches-stripes records 0 group packed epoch map outs))
             (equal (cons (fq468-projection-postscale
                           (fq468-projection-commit-row (car operands) (cdr operands) row stale t)
                           (acl2::ssv-meta-multiplier meta row))
                          (logext 8 exponent))
                    (cons (nth row (acl2::ssv-group-values frame (acl2::ssv-stripes image weight-base) meta 0))
                          (nth row (acl2::ssv-group-exponents (car rms) meta 0))))))
  :hints (("Goal"
           :use (fq468-projection-surviving-qkv-job-admissions-use-the-model-rms-frame
                 (:instance fq468-projection-accepted-group-operands-supply-the-model-raw-row
                   (records (fq468-projection-activation-admissions clocks map (fq468-after-clocks age epoch) age outs))
                   (frame (cdr (acl2::ssv-rms-norm (acl2::ssv-embedding token image) image)))
                   (input-exp (car (acl2::ssv-rms-norm (acl2::ssv-embedding token image) image)))
                   (packed (acl2::ssv-region image weight-base 640)) (meta (acl2::ssv-region image meta-base 8))))
           :in-theory (e/d (acl2::ssv-stripes)
                            (fq468-after-clocks fq468-projection-activation-admissions
                             fq468-projection-activation-latch-matches-column fq468-projection-activation-schedule-window
                             fq468-projection-admissions-have-loaded-columns fq468-projection-admissions-use-model-words
                             fq468-projection-group-matches-stripes fq468-projection-group-operand-lists
                             fq468-projection-a16-list-p fq468-projection-postscale fq468-projection-commit-row
                             acl2::ssv-rms-norm acl2::ssv-embedding acl2::ssv-region acl2::ssv-stripes-from
                             acl2::ssv-meta-multiplier acl2::ssv-meta-exponent acl2::ssv-group-values
                             acl2::ssv-group-exponents logext nth))
           :do-not-induct t))
  :rule-classes nil)
