(in-package "SV")

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-rotary-table-base (kind position)
  (if (< position 128)
      (if (equal kind 0) 214261 214517)
    (if (equal kind 0) 219382 223222)))

(defund fq468-rotary-table-position (position)
  (if (< position 128) position (- position 128)))

(defund fq468-rotary-table-word (kind position coordinate)
  (+ (fq468-rotary-table-base kind position)
     (* 2 (fq468-rotary-table-position position))
     (logtail 4 coordinate)))

(defund fq468-rotary-table-slot (coordinate)
  (loghead 4 coordinate))

(defund fq468-rotary-signed-word-lane (word lane)
  (logext 16 (logtail (* 16 lane) word)))

(defund fq468-rotary-table-coefficient (kind position coordinate image)
  (fq468-rotary-signed-word-lane
   (nth (fq468-rotary-table-word kind position coordinate) image)
   (fq468-rotary-table-slot coordinate)))

(defthm fq468-rotary-table-selection-stays-in-its-own-image-region
  (let* ((word (fq468-rotary-table-word kind position coordinate))
         (base (fq468-rotary-table-base kind position))
         (position-count (if (< position 128) 128 1920)))
    (implies (and (unsigned-byte-p 11 position) (unsigned-byte-p 5 coordinate)
                  (or (equal kind 0) (equal kind 1)))
             (and (<= base word) (< word (+ base (* 2 position-count)))
                  (unsigned-byte-p 19 word)
                  (equal (+ (* 16 (- word base)) (fq468-rotary-table-slot coordinate))
                         (+ (* 32 (fq468-rotary-table-position position)) coordinate)))))
  :hints (("Goal"
           :use ((:instance bitops::logapp-of-logtail (acl2::n 4) (acl2::x coordinate))
                 (:instance bitops::unsigned-byte-p-of-logtail (acl2::size 4) (acl2::i coordinate) (acl2::size1 1)))
           :in-theory (e/d (fq468-rotary-table-word fq468-rotary-table-base fq468-rotary-table-position
                            fq468-rotary-table-slot logapp unsigned-byte-p integer-range-p)
                           (loghead logtail bitops::logapp-of-logtail))
           :do-not-induct t))
  :rule-classes nil)
