(in-package "SV")
(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))
(include-book "centaur/bitops/ihsext-basics" :dir :system)
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defun qpw-wordsp (xs)
 (if (consp xs) (and (unsigned-byte-p 256 (car xs)) (qpw-wordsp (cdr xs))) (equal xs nil)))
(defun qpw-addressed (start xs)
 (if (consp xs) (cons (cons start (car xs)) (qpw-addressed (+ 1 start) (cdr xs))) nil))
(local (defthm qpw-wordsp-cdr
 (implies (qpw-wordsp xs) (qpw-wordsp (cdr xs)))
 :hints (("Goal" :in-theory (enable qpw-wordsp)))))
(defthmd qpw-pack-is-the-original-word-concatenation
 (implies (qpw-wordsp xs)
   (equal (acl2::ssv-pack-words xs)
     (if (consp xs) (logapp 256 (car xs) (acl2::ssv-pack-words (cdr xs))) 0)))
 :hints (("Goal" :expand ((acl2::ssv-pack-words xs))
          :in-theory (enable qpw-wordsp logapp acl2::loghead-identity unsigned-byte-p integer-range-p))))
(defun qpw-tail-induct (n xs)
 (if (zp n) xs (qpw-tail-induct (1- n) (cdr xs))))
(defthm qpw-tail-of-packed-words
 (implies (and (natp n) (qpw-wordsp xs))
    (equal (logtail (* 256 n) (acl2::ssv-pack-words xs))
           (acl2::ssv-pack-words (nthcdr n xs))))
 :hints (("Goal" :induct (qpw-tail-induct n xs)
   :in-theory (e/d (qpw-tail-induct nthcdr qpw-wordsp bitops::logtail-of-logapp-2)
                 (acl2::ssv-pack-words logapp logtail acl2::nthcdr-of-cdr)))
  ("Subgoal *1/2" :use qpw-pack-is-the-original-word-concatenation)
  ("Subgoal *1/1" :use qpw-pack-is-the-original-word-concatenation)))
(defthm qpw-low-word
 (implies (and (qpw-wordsp xs) (consp xs))
   (equal (loghead 256 (acl2::ssv-pack-words xs)) (car xs)))
 :hints (("Goal" :use qpw-pack-is-the-original-word-concatenation :in-theory (e/d (qpw-wordsp acl2::loghead-identity)
                                  (acl2::ssv-pack-words logapp loghead)))))
(defun qpw-lookup-induct (n start xs)
 (if (zp n) (list start xs) (qpw-lookup-induct (1- n) (+ 1 start) (cdr xs))))
(defthm qpw-addressed-lookup
 (implies (and (natp start) (natp n) (< n (len xs)))
   (equal (assoc-equal (+ start n) (qpw-addressed start xs))
          (cons (+ start n) (nth n xs))))
 :hints (("Goal" :induct (qpw-lookup-induct n start xs)
   :in-theory (enable qpw-lookup-induct qpw-addressed nth len))))

(defthm qpw-wordsp-nthcdr
 (implies (qpw-wordsp xs) (qpw-wordsp (nthcdr n xs)))
 :hints (("Goal" :induct (qpw-tail-induct n xs) :in-theory (enable qpw-tail-induct qpw-wordsp nthcdr))))
(defthm qpw-low-word-total
 (implies (qpw-wordsp xs)
   (equal (loghead 256 (acl2::ssv-pack-words xs)) (nfix (car xs))))
 :hints (("Goal" :use qpw-pack-is-the-original-word-concatenation
   :in-theory (e/d (qpw-wordsp acl2::loghead-identity) (acl2::ssv-pack-words logapp loghead)))))
(defthm qpw-low-pair
 (implies (qpw-wordsp xs)
   (equal (loghead 512 (acl2::ssv-pack-words xs))
          (logapp 256 (nfix (car xs)) (nfix (cadr xs)))))
 :hints (("Goal" :use qpw-pack-is-the-original-word-concatenation
   :in-theory (e/d (qpw-wordsp) (acl2::ssv-pack-words logapp loghead)))))
(local (defthm qpw-cadr-nthcdr
 (implies (natp n) (equal (cadr (nthcdr n xs)) (nth (+ 1 n) xs)))
 :hints (("Goal" :induct (qpw-tail-induct n xs) :in-theory (enable qpw-tail-induct nthcdr nth)))))
(defthm qpw-indexed-pair
 (implies (and (natp n) (qpw-wordsp xs))
   (equal (loghead 512 (logtail (* 256 n) (acl2::ssv-pack-words xs)))
          (logapp 256 (nfix (nth n xs)) (nfix (nth (+ 1 n) xs)))))
 :hints (("Goal" :in-theory (e/d (acl2::car-of-nthcdr) (acl2::ssv-pack-words logapp loghead nthcdr nth)))))
(defthm qpw-slice-in-two-words
 (implies (and (natp n) (unsigned-byte-p 8 offset) (qpw-wordsp xs))
   (equal (loghead 10 (logtail offset (logapp 256 (nfix (nth n xs)) (nfix (nth (+ 1 n) xs)))))
          (loghead 10 (logtail (+ offset (* 256 n)) (acl2::ssv-pack-words xs)))))
 :hints (("Goal" :use qpw-indexed-pair
   :in-theory (e/d (unsigned-byte-p integer-range-p) (qpw-indexed-pair qpw-tail-of-packed-words qpw-low-pair acl2::ssv-pack-words logapp loghead logtail nth)))))
(defthm qpw-slice-in-one-word
 (implies (and (natp offset) (<= offset 246))
   (equal (loghead 10 (logtail offset (logapp 256 low high)))
          (loghead 10 (logtail offset low))))
 :hints (("Goal" :in-theory (disable logapp loghead logtail))))
(defthm qpw-no-lookup-outside
 (implies (and (integerp start) (integerp address)
               (or (< address start) (<= (+ start (len xs)) address)))
   (not (assoc-equal address (qpw-addressed start xs))))
 :hints (("Goal" :induct (qpw-addressed start xs)
   :in-theory (enable qpw-addressed len))))

(defthm qpw-scalar-bits-are-loghead-logtail
 (implies (and (natp pos) (natp width))
   (equal (acl2::ssv-bits x pos width) (loghead width (logtail pos x))))
 :hints (("Goal" :in-theory (enable acl2::ssv-bits bitops::expt-2-is-ash logtail))))
(defthm qpw-word-offset-reconstruction
 (implies (integerp pos)
  (equal (+ (* 256 (logtail 8 pos)) (loghead 8 pos)) pos))
 :hints (("Goal" :use ((:instance acl2::logapp-loghead-logtail (size 8) (i pos)))
   :in-theory (enable logapp))))

; This finite check concerns the 8/10-bit encoding definition, not token frames.
(local (defun qpw-signed-check (n width)
 (if (zp n) t
   (and (equal (acl2::ssv-signed (1- n) width) (logext width (1- n)))
        (qpw-signed-check (1- n) width)))))
(local (defthm qpw-signed-check-at-index
 (implies (and (natp x) (natp n) (< x n) (qpw-signed-check n width))
   (equal (acl2::ssv-signed x width) (logext width x)))
 :hints (("Goal" :induct (qpw-signed-check n width)
   :in-theory (e/d (qpw-signed-check) (acl2::ssv-signed logext))))))
(local (assert-event (and (qpw-signed-check 256 8) (qpw-signed-check 1024 10))))
(defthm qpw-scalar-signed8-is-logext
 (implies (unsigned-byte-p 8 x) (equal (acl2::ssv-signed x 8) (logext 8 x)))
 :hints (("Goal" :use ((:instance qpw-signed-check-at-index (n 256) (width 8)))
   :in-theory (e/d (unsigned-byte-p integer-range-p) (qpw-signed-check-at-index acl2::ssv-signed logext)))))
(defthm qpw-scalar-signed10-is-logext
 (implies (unsigned-byte-p 10 x) (equal (acl2::ssv-signed x 10) (logext 10 x)))
 :hints (("Goal" :use ((:instance qpw-signed-check-at-index (n 1024) (width 10)))
   :in-theory (e/d (unsigned-byte-p integer-range-p) (qpw-signed-check-at-index acl2::ssv-signed logext)))))

(local (include-book "arithmetic-3/top" :dir :system))
(defthm qpw-ten-bit-final-word
 (implies (natp pos)
  (equal (logtail 8 (+ 9 pos))
    (+ (logtail 8 pos) (if (<= (loghead 8 pos) 246) 0 1))))
 :hints (("Goal" :use ((:instance acl2::floor-bounds-1 (x (+ 9 pos)) (y 256))
                              (:instance acl2::mod-bounds-1 (x pos) (y 256))
                              (:instance qpw-word-offset-reconstruction))
   :do-not '(generalize eliminate-destructors)
   :in-theory (e/d (logtail loghead) (qpw-word-offset-reconstruction acl2::floor-mod-elim-weak)))))
(defthm qpw-nth-natural
 (implies (qpw-wordsp xs) (equal (nfix (nth n xs)) (if (< (nfix n) (len xs)) (nth n xs) 0)))
 :hints (("Goal" :induct (qpw-tail-induct n xs) :in-theory (enable qpw-tail-induct qpw-wordsp nth len))))
(in-theory (union-theories '(qpw-ten-bit-final-word qpw-nth-natural)
                           (current-theory 'qpw-scalar-signed10-is-logext)))
(defun qpw-read10 (pos words)
 (let* ((start (logtail 8 pos)) (end (logtail 8 (+ 9 pos)))
        (lo (nfix (nth start words))) (hi (nfix (nth end words))))
  (logext 10 (loghead 10 (logtail (loghead 8 pos)
                       (if (equal start end) lo (logapp 256 lo hi)))))))
(defthm qpw-addressed-ten-bit-field-is-the-packed-bit-field
 (implies (and (natp pos) (qpw-wordsp words))
  (equal (qpw-read10 pos words)
    (acl2::ssv-signed (acl2::ssv-bits (acl2::ssv-pack-words words) pos 10) 10)))
 :hints (("Goal" :use ((:instance qpw-slice-in-two-words
                (n (logtail 8 pos)) (offset (loghead 8 pos)) (xs words))
             (:instance qpw-word-offset-reconstruction))
   :in-theory (e/d (qpw-read10) (qpw-slice-in-two-words qpw-word-offset-reconstruction
      qpw-nth-natural acl2::ssv-pack-words acl2::ssv-signed acl2::ssv-bits logapp loghead logtail logext)))))

(defthm qpw-low-tail-reconstruction
 (implies (and (natp width) (integerp pos))
  (equal (+ (* (expt 2 width) (logtail width pos)) (loghead width pos)) pos))
 :hints (("Goal" :use ((:instance acl2::logapp-loghead-logtail (size width) (i pos)))
   :in-theory (enable logapp))))
(defthm qpw-indexed-word
 (implies (and (natp n) (qpw-wordsp xs))
   (equal (loghead 256 (logtail (* 256 n) (acl2::ssv-pack-words xs))) (nfix (nth n xs))))
 :hints (("Goal" :in-theory (e/d (acl2::car-of-nthcdr) (acl2::ssv-pack-words logapp loghead nthcdr nth)))))
(defthm qpw-field-within-indexed-word
 (implies (and (natp n) (natp offset) (natp width) (<= (+ offset width) 256) (qpw-wordsp xs))
  (equal (loghead width (logtail offset (nfix (nth n xs))))
         (loghead width (logtail (+ offset (* 256 n)) (acl2::ssv-pack-words xs)))))
 :hints (("Goal" :use qpw-indexed-word
  :do-not-induct t
  :in-theory (disable qpw-wordsp nfix qpw-indexed-word qpw-tail-of-packed-words qpw-low-word-total qpw-low-word
                      qpw-nth-natural acl2::ssv-pack-words logapp loghead logtail nth))))
(defthm qpw-metadata-record-is-packed-row
 (implies (and (unsigned-byte-p 6 row) (qpw-wordsp xs))
  (equal (loghead 32 (logtail (* 32 (loghead 3 row)) (nfix (nth (logtail 3 row) xs))))
         (acl2::ssv-bits (acl2::ssv-pack-words xs) (* 32 row) 32)))
 :hints (("Goal" :use ((:instance qpw-field-within-indexed-word
                          (n (logtail 3 row)) (offset (* 32 (loghead 3 row))) (width 32))
                      (:instance qpw-low-tail-reconstruction (width 3) (pos row)))
  :in-theory (e/d (unsigned-byte-p integer-range-p)
   (qpw-field-within-indexed-word qpw-low-tail-reconstruction qpw-nth-natural
    acl2::ssv-pack-words acl2::ssv-bits loghead logtail nth)))))
(defthm qpw-stripe-row-is-the-flat-ten-bit-field
 (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 8 column))
  (equal (acl2::ssv-w10 (acl2::ssv-stripe packed column) row)
         (acl2::ssv-signed (acl2::ssv-bits packed (+ (* 640 column) (* 10 row)) 10) 10)))
 :hints (("Goal" :in-theory (e/d (acl2::ssv-w10 acl2::ssv-stripe unsigned-byte-p integer-range-p)
                                   (acl2::ssv-bits acl2::ssv-signed loghead logtail logext)))))
(defthm qpw-metadata-fields-are-record-fields
 (implies (unsigned-byte-p 6 row)
  (let ((record (acl2::ssv-bits meta (* 32 row) 32)))
   (and (equal (acl2::ssv-meta-exponent meta row) (logext 8 (loghead 8 record)))
        (equal (acl2::ssv-meta-multiplier meta row) (loghead 16 (logtail 8 record)))
        (equal (acl2::ssv-meta-padding meta row) (loghead 8 (logtail 24 record))))))
 :hints (("Goal" :in-theory (e/d (acl2::ssv-meta-exponent acl2::ssv-meta-multiplier
                  acl2::ssv-meta-padding unsigned-byte-p integer-range-p)
                 (acl2::ssv-bits acl2::ssv-signed loghead logtail logext)))))
