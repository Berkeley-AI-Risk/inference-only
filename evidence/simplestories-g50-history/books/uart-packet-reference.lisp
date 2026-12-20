(in-package "SV")

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-uart-framed-character (n offset byte)
  (if (zp n)
      nil
    (cons (if (logbitp (floor offset 217) (+ 512 (* 2 byte))) 1 0)
          (fq468-uart-framed-character (1- n) (+ 1 offset) byte))))

(defun fq468-reference-uart-packet-pin-samples (bytes)
  (if (endp bytes)
      nil
    (append (fq468-uart-framed-character 2170 0 (car bytes))
            (fq468-reference-uart-packet-pin-samples (cdr bytes)))))

(defthmd fq468-framed-uart-character-has-the-requested-number-of-samples
  (equal (len (fq468-uart-framed-character n offset byte)) (nfix n))
  :hints (("Goal" :induct (fq468-uart-framed-character n offset byte)
           :in-theory (disable logbitp floor))))

(defthm fq468-reference-uart-packet-has-2170-samples-per-byte
  (equal (len (fq468-reference-uart-packet-pin-samples bytes)) (* 2170 (len bytes)))
  :hints (("Goal" :induct (fq468-reference-uart-packet-pin-samples bytes)
           :in-theory (e/d (fq468-framed-uart-character-has-the-requested-number-of-samples)
                           (fq468-uart-framed-character))))
  :rule-classes nil)
