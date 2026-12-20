(in-package "SV")
(include-book "embedding-packed-words" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defthm qpi-scalar-group-and-row-are-source-group-and-row
 (implies (natp token)
  (and (equal (floor token 64) (logtail 6 token))
       (equal (mod token 64) (loghead 6 token))))
 :rule-classes nil
 :hints (("Goal" :in-theory (enable loghead logtail))))
(defthm qpi-token-metadata-word-and-row
 (implies (natp token)
  (and (equal (logtail 3 token)
              (+ (* 8 (logtail 6 token)) (logtail 3 (loghead 6 token))))
       (equal (loghead 3 (loghead 6 token)) (loghead 3 token))))
 :rule-classes nil
 :hints (("Goal" :use ((:instance qpw-low-tail-reconstruction (width 3) (pos (logtail 3 token))))
  :in-theory (disable qpw-low-tail-reconstruction loghead logtail))))
(local (include-book "arithmetic-3/top" :dir :system))
(defthm qpi-every-legal-token-selects-one-of-the-63-groups
 (implies (and (unsigned-byte-p 12 token) (< token 4019))
  (and (natp token) (natp (logtail 6 token)) (< (logtail 6 token) 63)
       (unsigned-byte-p 6 (loghead 6 token))))
 :rule-classes nil
 :hints (("Goal" :use ((:instance acl2::floor-bounds-1 (x token) (y 64)))
  :in-theory (enable unsigned-byte-p integer-range-p logtail))))
(defthm qpi-every-legal-weight-field-stays-in-its-640-word-group
 (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 8 column))
  (let ((pos (+ (* 640 column) (* 10 row))))
   (and (natp pos) (natp (logtail 8 pos)) (< (logtail 8 pos) 640)
        (natp (logtail 8 (+ 9 pos))) (< (logtail 8 (+ 9 pos)) 640))))
 :rule-classes nil
 :hints (("Goal" :use ((:instance acl2::floor-bounds-1 (x (+ (* 640 column) (* 10 row))) (y 256))
                      (:instance acl2::floor-bounds-1 (x (+ 9 (* 640 column) (* 10 row))) (y 256)))
  :in-theory (enable unsigned-byte-p integer-range-p logtail))))
