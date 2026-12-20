(in-package "ACL2")

(include-book "centaur/bitops/ihsext-basics" :dir :system
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil)

(defthm fq468-width-adapter-pair-splits-five-packed-words-at-bit-640
  (let* ((stream (logapp 256 w0 (logapp 256 w1 (logapp 256 w2 (logapp 256 w3 w4)))))
         (even (logapp 256 w0 (logapp 256 w1 (loghead 128 w2))))
         (odd (logapp 128 (logtail 128 w2) (logapp 256 w3 w4))))
    (implies (and (unsigned-byte-p 256 w0) (unsigned-byte-p 256 w1) (unsigned-byte-p 256 w2)
                  (unsigned-byte-p 256 w3) (unsigned-byte-p 256 w4))
             (and (equal (loghead 640 stream) even)
                  (equal (logtail 640 stream) odd)
                  (unsigned-byte-p 640 even) (unsigned-byte-p 640 odd))))
  :hints (("Goal"
           :in-theory (enable bitops::loghead-of-logapp-split bitops::logtail-of-logapp-split)))
  :rule-classes nil)

(local (defthm fq468-rejoin-at-bit-640
  (implies (integerp stream)
           (equal (logapp 640 (loghead 640 stream) (logtail 640 stream)) stream))
  :hints (("Goal" :in-theory (enable bitops::logapp-of-loghead bitops::logapp-of-logtail)))
  :rule-classes nil))

(defthm fq468-width-adapter-pair-preserves-all-packed-bits
  (implies (and (unsigned-byte-p 256 w0) (unsigned-byte-p 256 w1) (unsigned-byte-p 256 w2)
                (unsigned-byte-p 256 w3) (unsigned-byte-p 256 w4))
           (equal (logapp 640 (logapp 256 w0 (logapp 256 w1 (loghead 128 w2)))
                              (logapp 128 (logtail 128 w2) (logapp 256 w3 w4)))
                  (logapp 256 w0 (logapp 256 w1 (logapp 256 w2 (logapp 256 w3 w4))))))
  :hints (("Goal"
           :use (fq468-width-adapter-pair-splits-five-packed-words-at-bit-640
                 (:instance fq468-rejoin-at-bit-640
                   (stream (logapp 256 w0 (logapp 256 w1 (logapp 256 w2 (logapp 256 w3 w4)))))))
           :in-theory (disable bitops::loghead-of-logapp-1 bitops::loghead-of-logapp-2
                               bitops::logtail-of-logapp-1 bitops::logtail-of-logapp-2
                               bitops::logapp-of-loghead bitops::logapp-of-logtail)))
  :rule-classes nil)
