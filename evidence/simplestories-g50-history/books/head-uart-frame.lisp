(in-package "SV")

(include-book "centaur/bitops/ihsext-basics" :dir :system
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The archived successful-STEP frame uses the high-first x^8+x^2+x+1
; recurrence. The two payload bytes are low byte then zero-extended nibble.
(defun fq468-uart-crc-bits (n value)
  (if (zp n)
      (loghead 8 value)
    (fq468-uart-crc-bits
     (1- n) (logxor (loghead 8 (ash value 1))
                    (if (logbitp 7 value) 7 0)))))

(defund fq468-uart-crc-byte (crc byte)
  (fq468-uart-crc-bits 8 (logxor crc byte)))

(defund fq468-uart-token-crc (token)
  (fq468-uart-crc-byte
   (fq468-uart-crc-byte (fq468-uart-crc-byte (fq468-uart-crc-byte 0 90) 129)
                        (loghead 8 token))
   (logtail 8 token)))

(defund fq468-uart-step-frame (token)
  (list 90 129 (loghead 8 token) (logtail 8 token) (fq468-uart-token-crc token)))

(defund fq468-uart-frame-token (bytes)
  (logapp 8 (nth 2 bytes) (nth 3 bytes)))

(defthm fq468-uart-step-frame-recovers-the-token
  (implies (unsigned-byte-p 12 token)
           (and (equal (fq468-uart-frame-token (fq468-uart-step-frame token)) token)
                (unsigned-byte-p 4 (nth 3 (fq468-uart-step-frame token)))))
  :hints (("Goal" :in-theory (e/d (fq468-uart-step-frame fq468-uart-frame-token)
                                  (logapp loghead logtail fq468-uart-token-crc))))
  :rule-classes nil)
