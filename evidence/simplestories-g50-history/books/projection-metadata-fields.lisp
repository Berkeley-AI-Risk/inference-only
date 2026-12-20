(in-package "SV")

(include-book "projection-metadata-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-packed-words" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthm fq468-projection-packed-words-are-integer
  (integerp (acl2::ssv-pack-words xs))
  :hints (("Goal" :induct (acl2::ssv-pack-words xs)
           :in-theory (enable acl2::ssv-pack-words)))
  :rule-classes :type-prescription))

(local (defthm fq468-projection-packed-word-is-natural
  (implies (qpw-wordsp xs)
           (equal (nfix (nth n xs)) (if (< (nfix n) (len xs)) (nth n xs) 0)))
  :hints (("Goal" :induct (qpw-tail-induct n xs)
           :in-theory (enable qpw-tail-induct qpw-wordsp nth len)))))

(local (defthm fq468-projection-packed-word-at-index
  (implies (and (natp n) (qpw-wordsp xs))
           (equal (loghead 256 (logtail (* 256 n) (acl2::ssv-pack-words xs)))
                  (nfix (nth n xs))))
  :hints (("Goal" :in-theory (e/d (acl2::car-of-nthcdr)
                                   (acl2::ssv-pack-words logapp loghead nthcdr nth))))))

(local (defthm fq468-projection-packed-field-at-index
  (implies (and (natp n) (natp offset) (natp width)
                (<= (+ offset width) 256) (qpw-wordsp xs))
           (equal (loghead width (logtail offset (nfix (nth n xs))))
                  (loghead width (logtail (+ offset (* 256 n)) (acl2::ssv-pack-words xs)))))
  :hints (("Goal" :use qpw-field-within-indexed-word
           :do-not-induct t
           :in-theory (theory 'minimal-theory)))))

(local (defthm fq468-projection-metadata-offset-recombines-word-and-slot
  (implies (integerp row)
           (equal (+ (* 8 (logtail 3 row)) (loghead 3 row)) row))
  :hints (("Goal" :use ((:instance acl2::logapp-loghead-logtail (size 3) (i row)))
           :in-theory (enable logapp)))
  :rule-classes nil))

(local (defthm fq468-projection-packed-metadata-record
  (implies (and (unsigned-byte-p 6 row) (qpw-wordsp xs))
           (equal (loghead 32 (logtail (* 32 (loghead 3 row)) (nfix (nth (logtail 3 row) xs))))
                  (acl2::ssv-bits (acl2::ssv-pack-words xs) (* 32 row) 32)))
  :hints (("Goal" :use ((:instance fq468-projection-packed-field-at-index
                          (n (logtail 3 row)) (offset (* 32 (loghead 3 row))) (width 32))
                        fq468-projection-metadata-offset-recombines-word-and-slot)
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (fq468-projection-packed-field-at-index
                            fq468-projection-packed-word-is-natural
                            acl2::ssv-pack-words acl2::ssv-bits loghead logtail nth))))))

(local (defun fq468-projection-packed-byte-sign-agreement (n)
  (if (zp n) t
    (and (equal (acl2::ssv-signed (1- n) 8) (logext 8 (1- n)))
         (fq468-projection-packed-byte-sign-agreement (1- n))))))

(local (defthm fq468-projection-packed-byte-sign-agreement-at-index
  (implies (and (natp x) (natp n) (< x n) (fq468-projection-packed-byte-sign-agreement n))
           (equal (acl2::ssv-signed x 8) (logext 8 x)))
  :hints (("Goal" :induct (fq468-projection-packed-byte-sign-agreement n)
           :in-theory (disable acl2::ssv-signed logext)))))

(local (assert-event (fq468-projection-packed-byte-sign-agreement 256)))

(local (defthm fq468-projection-packed-byte-sign-is-logext
  (implies (unsigned-byte-p 8 x)
           (equal (acl2::ssv-signed x 8) (logext 8 x)))
  :hints (("Goal" :use ((:instance fq468-projection-packed-byte-sign-agreement-at-index (n 256)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (fq468-projection-packed-byte-sign-agreement-at-index acl2::ssv-signed logext))))))

(local (defthm fq468-projection-packed-metadata-component-fields
  (implies (unsigned-byte-p 6 row)
           (let ((record (acl2::ssv-bits meta (* 32 row) 32)))
             (and (equal (acl2::ssv-meta-exponent meta row) (logext 8 (loghead 8 record)))
                  (equal (acl2::ssv-meta-multiplier meta row) (loghead 16 (logtail 8 record))))))
  :hints (("Goal" :in-theory (e/d (acl2::ssv-meta-exponent acl2::ssv-meta-multiplier
                                  unsigned-byte-p integer-range-p)
                                 (acl2::ssv-bits acl2::ssv-signed loghead logtail logext))))))

(local (defthm fq468-projection-model-metadata-slice-words-have-width
  (implies (and (natp n) (qpw-wordsp words) (<= n (len words)))
           (qpw-wordsp (take n words)))
  :hints (("Goal" :induct (qpw-tail-induct n words)
           :in-theory (enable qpw-tail-induct qpw-wordsp take)))))

(defthm fq468-projection-model-word-record-decodes-the-packed-metadata-fields
  (let* ((word (nth (+ base (logtail 3 lane)) image))
         (record (fq468-projection-metadata-record word (loghead 3 lane)))
         (meta (acl2::ssv-region image base 8)))
    (implies (and (natp base) (unsigned-byte-p 6 lane) (qpw-wordsp image)
                  (<= (+ base 8) (len image)))
             (and (equal (logext 8 (loghead 8 record)) (acl2::ssv-meta-exponent meta lane))
                  (equal (loghead 16 (logtail 8 record)) (acl2::ssv-meta-multiplier meta lane)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-packed-metadata-record (row lane) (xs (take 8 (nthcdr base image))))
                 (:instance fq468-projection-packed-metadata-component-fields
                            (row lane) (meta (acl2::ssv-region image base 8)))
                 (:instance bitops::unsigned-byte-p-of-logtail (acl2::size1 3) (acl2::size 3) (acl2::i lane)))
           :in-theory (e/d (acl2::ssv-region fq468-projection-metadata-record unsigned-byte-p integer-range-p)
                           (fq468-projection-packed-metadata-record fq468-projection-packed-metadata-component-fields
                            qpw-wordsp acl2::ssv-bits acl2::ssv-pack-words acl2::ssv-meta-exponent
                            acl2::ssv-meta-multiplier bitops::loghead-of-loghead-1 bitops::loghead-of-loghead-2
                            bitops::logtail-of-loghead bitops::cancel-loghead-under-logext bitops::unsigned-byte-p-of-logtail
                            acl2::loghead-loghead acl2::logtail-loghead acl2::logtail-logtail
                            bitops::logtail-of-logtail acl2::logext-identity acl2::loghead-identity
                            qpw-scalar-bits-are-loghead-logtail
                            loghead logtail logext nth nthcdr take))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-metadata-lane-splits-into-its-reader-cursors
  (implies (and (unsigned-byte-p 3 word-index) (unsigned-byte-p 3 slot))
           (let ((lane (+ (* 8 word-index) slot)))
             (and (unsigned-byte-p 6 lane) (equal (logtail 3 lane) word-index) (equal (loghead 3 lane) slot))))
  :hints (("Goal"
           :use ((:instance bitops::logtail-of-logapp-2 (acl2::n 3) (acl2::size 3) (acl2::i slot) (acl2::j word-index))
                 (:instance bitops::loghead-of-logapp-1 (acl2::n 3) (acl2::size 3) (acl2::i slot) (acl2::j word-index)))
           :in-theory (e/d (logapp unsigned-byte-p integer-range-p)
                            (loghead logtail bitops::logtail-of-logapp-2 bitops::loghead-of-logapp-1))))
  :rule-classes nil))

(defthm fq468-projection-accepted-metadata-is-the-fixed-row-multiplier-and-exponent
  (let* ((end (fq468-after-clocks n k))
         (word-index (fq468-frame-buffer-pin map 'metadata-word-index end outs))
         (slot (fq468-frame-buffer-pin map 'metadata-slot end outs))
         (lane (+ (* 8 word-index) slot))
         (meta (acl2::ssv-region image base 8)))
    (implies (and (fq468-projection-model-region-invariant base issued returned owner-map k outs)
                  (fq468-projection-metadata-word-invariant base returned map k outs image)
                  (fq468-projection-metadata-window n k base issued returned group lanes map owner-map outs image)
                  (fq468-projection-metadata-reader-clock group lanes map owner-map end outs)
                  (fq468-projection-metadata-emits-p map end outs)
                  (qpw-wordsp image) (<= (+ base 8) (len image)))
             (and (equal (logext 8 (fq468-frame-buffer-pin map 'metadata-exponent end outs))
                         (acl2::ssv-meta-exponent meta lane))
                  (equal (fq468-frame-buffer-pin map 'metadata-multiplier end outs)
                         (acl2::ssv-meta-multiplier meta lane)))))
  :hints (("Goal"
           :use (fq468-projection-metadata-emission-decodes-the-ordered-model-response
                 (:instance fq468-projection-metadata-lane-splits-into-its-reader-cursors
                   (word-index (fq468-frame-buffer-pin map 'metadata-word-index (fq468-after-clocks n k) outs))
                   (slot (fq468-frame-buffer-pin map 'metadata-slot (fq468-after-clocks n k) outs)))
                 (:instance fq468-projection-model-word-record-decodes-the-packed-metadata-fields
                   (lane (+ (* 8 (fq468-frame-buffer-pin map 'metadata-word-index (fq468-after-clocks n k) outs))
                            (fq468-frame-buffer-pin map 'metadata-slot (fq468-after-clocks n k) outs)))))
           :in-theory (e/d (fq468-projection-metadata-reader-clock fq468-projection-model-region-invariant)
                            (fq468-frame-buffer-pin fq468-after-clocks fq468-projection-metadata-record
                             fq468-projection-metadata-emits-p fq468-projection-metadata-window
                             fq468-projection-metadata-word-invariant fq468-projection-model-response-p
                             fq468-projection-ddr-consistent fq468-projection-model-pending-region
                             acl2::ssv-region acl2::ssv-meta-exponent acl2::ssv-meta-multiplier
                             qpw-wordsp nth loghead logtail logext))
           :do-not-induct t))
  :rule-classes nil)
