(in-package "SV")
;; Exact numerical definitions and events from the three pinned original books.
(include-book "centaur/bitops/ihsext-basics" :dir :system)
(local (include-book "arithmetic-3/top" :dir :system))
(defun hc-raw-greater (left lexp right rexp)
  (let* ((lv (logext 50 left))
         (rv (logext 50 right))
         (difference (- (logext 8 lexp) (logext 8 rexp))))
    (case difference
      (-2 (> lv (* 4 rv)))
      (-1 (> lv (* 2 rv)))
      (0 (> lv rv))
      (1 (> (* 2 lv) rv))
      (2 (> (* 4 lv) rv))
      (otherwise nil))))

(defun hc-aligned-score (word exponent basis)
  (let ((value (logext 50 word))
        (gap (- basis (logext 8 exponent))))
    (case gap (0 (* 4 value)) (1 (* 2 value)) (2 value) (otherwise 0))))

(defun hc-exponent-qualifies (encoded basis)
  (let ((gap (- basis (logext 8 encoded))))
    (or (equal gap 0) (equal gap 1) (equal gap 2))))

(defthm hc-basis-alignment-gives-the-original-strict-order
  (implies (and (integerp basis)
                (hc-exponent-qualifies lx basis) (hc-exponent-qualifies rx basis))
           (equal (hc-raw-greater lv lx rv rx)
                  (> (hc-aligned-score lv lx basis) (hc-aligned-score rv rx basis))))
  :hints (("Goal" :in-theory (e/d (hc-raw-greater hc-aligned-score hc-exponent-qualifies)
                                  (logext))
           :do-not-induct t))
  :rule-classes nil)
(in-theory (disable logext loghead hc-aligned-score hc-exponent-qualifies))

(defmacro hc-tuple-id (tuple) `(car ,tuple))
(defmacro hc-tuple-score (tuple) `(cadr ,tuple))
(defmacro hc-tuple-exp (tuple) `(caddr ,tuple))

(defun hc-tuple-score-in-basis (tuple basis)
  (hc-aligned-score (hc-tuple-score tuple) (hc-tuple-exp tuple) basis))

(defun hc-in-order-row (tuple index basis)
  (and (consp tuple)
       (equal (hc-tuple-id tuple) index)
       (hc-exponent-qualifies (hc-tuple-exp tuple) basis)))

(defun hc-reverse-prefix (rows index basis)
  (if (endp rows)
      (and (not rows) (equal index 0))
    (and (posp index)
         (<= index 4019)
         (hc-in-order-row (car rows) (1- index) basis)
         (hc-reverse-prefix (cdr rows) (1- index) basis))))

(defun hc-first-maximum (rows basis)
  (if (endp rows)
      nil
    (let* ((candidate (car rows))
           (old (hc-first-maximum (cdr rows) basis)))
      (if (or (not old)
              (> (hc-tuple-score-in-basis candidate basis)
                 (hc-tuple-score-in-basis old basis)))
          candidate old))))

(defthm hc-reverse-prefix-records-the-exact-number-of-inputs
  (implies (hc-reverse-prefix rows index basis)
           (equal (len rows) index))
  :hints (("Goal" :induct (hc-reverse-prefix rows index basis)
           :in-theory (disable hc-in-order-row))))

(defthm hc-row-in-a-prefix-has-a-smaller-id
  (implies (and (hc-reverse-prefix rows index basis) (member-equal candidate rows))
           (and (natp (hc-tuple-id candidate)) (< (hc-tuple-id candidate) index)
                (hc-exponent-qualifies (hc-tuple-exp candidate) basis)))
  :hints (("Goal" :induct (hc-reverse-prefix rows index basis))))

(defthm hc-maximum-is-an-actual-input
  (implies (and (hc-reverse-prefix rows index basis) (consp rows))
           (member-equal (hc-first-maximum rows basis) rows))
  :hints (("Goal" :induct (hc-reverse-prefix rows index basis)
           :in-theory (disable hc-in-order-row hc-tuple-score-in-basis))))

(defthm hc-first-maximum-compares-with-the-actual-strict-order
  (implies (and (integerp basis)
                (hc-reverse-prefix (cons candidate previous) index basis))
     (let ((old (hc-first-maximum previous basis)))
       (equal (hc-first-maximum (cons candidate previous) basis)
              (if (or (not old)
                      (hc-raw-greater (hc-tuple-score candidate) (hc-tuple-exp candidate)
                                      (hc-tuple-score old) (hc-tuple-exp old)))
                  candidate old))))
  :hints (("Goal"
           :use ((:instance hc-basis-alignment-gives-the-original-strict-order
                            (lv (hc-tuple-score candidate)) (lx (hc-tuple-exp candidate))
                            (rv (hc-tuple-score (hc-first-maximum previous basis)))
                            (rx (hc-tuple-exp (hc-first-maximum previous basis))))
                 (:instance hc-row-in-a-prefix-has-a-smaller-id
                            (rows previous) (index (1- index))
                            (candidate (hc-first-maximum previous basis)))
                 (:instance hc-maximum-is-an-actual-input
                            (rows previous) (index (1- index))))
           :in-theory (disable hc-raw-greater)
           :do-not-induct t))
  :rule-classes nil)
(in-theory (disable logext loghead hc-tuple-score-in-basis))

(defthm hc-folded-incumbent-is-present-for-a-nonempty-scan
  (implies (and (hc-reverse-prefix rows count basis) (consp rows))
           (consp (hc-first-maximum rows basis)))
  :hints (("Goal" :induct (hc-reverse-prefix rows count basis))))

(defthm hc-score-aligned-to-a-basis-is-an-integer
  (integerp (hc-tuple-score-in-basis tuple basis))
  :hints (("Goal" :in-theory (enable hc-tuple-score-in-basis hc-aligned-score)))
  :rule-classes :type-prescription)

(defthm hc-first-maximum-is-greatest-with-smallest-index-on-ties
  (let ((winner (hc-first-maximum rows basis)))
    (implies (and (hc-reverse-prefix rows count basis)
                  (member-equal row rows))
             (and (<= (hc-tuple-score-in-basis row basis)
                      (hc-tuple-score-in-basis winner basis))
                  (implies (equal (hc-tuple-score-in-basis row basis)
                                  (hc-tuple-score-in-basis winner basis))
                           (<= (hc-tuple-id winner) (hc-tuple-id row))))))
  :hints (("Goal" :induct (hc-reverse-prefix rows count basis)
           :in-theory (disable hc-exponent-qualifies))
          ("Subgoal *1/3"
           :use ((:instance hc-row-in-a-prefix-has-a-smaller-id
                            (rows (cdr rows)) (index (1- count))
                            (candidate (hc-first-maximum (cdr rows) basis)))
                 (:instance hc-maximum-is-an-actual-input
                            (rows (cdr rows)) (index (1- count))))
           :do-not-induct t))
  :rule-classes nil)
