(in-package "SV")

(include-book "uart-rx-framed-character" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-uart-rx-between-characters (previous)
  (if (null previous)
      '(0 0 0 0 0 0 1 1)
    (list 0 0 7 previous previous 0 1 1)))

(defun fq468-uart-rx-modeled-last-registers (samples registers)
  (if (endp samples)
      registers
    (fq468-uart-rx-modeled-last-registers (cdr samples) (fq468-uart-rx-advance (car samples) registers))))

(defund fq468-uart-rx-frame-pair-check (previous byte)
  (let ((samples (fq468-uart-framed-character 2170 0 byte))
        (initial (fq468-uart-rx-between-characters previous)))
    (and (equal (fq468-uart-rx-modeled-byte-events samples initial 0) (list (cons 2064 byte)))
         (equal (fq468-uart-rx-modeled-last-registers samples initial) (fq468-uart-rx-between-characters byte)))))

(defun fq468-uart-rx-check-current-bytes (n previous)
  (if (zp n)
      t
    (and (fq468-uart-rx-frame-pair-check previous (1- n))
         (fq468-uart-rx-check-current-bytes (1- n) previous))))

(defun fq468-uart-rx-check-previous-bytes (n)
  (if (zp n)
      t
    (and (fq468-uart-rx-check-current-bytes 256 (1- n))
         (fq468-uart-rx-check-previous-bytes (1- n)))))

(local
 (defthm fq468-uart-rx-check-covers-reset-and-all-previous-byte-values
   (and (fq468-uart-rx-check-current-bytes 256 nil)
        (fq468-uart-rx-check-previous-bytes 256))
   :hints (("Goal" :in-theory '((:executable-counterpart fq468-uart-rx-check-current-bytes)
                               (:executable-counterpart fq468-uart-rx-check-previous-bytes))))
   :rule-classes nil))

(local
 (defthm fq468-uart-rx-current-byte-check-yields-a-pair-at-each-valid-index
   (implies (and (natp n) (natp byte) (< byte n) (fq468-uart-rx-check-current-bytes n previous))
            (fq468-uart-rx-frame-pair-check previous byte))
   :hints (("Goal" :induct (fq468-uart-rx-check-current-bytes n previous)
            :in-theory (disable (tau-system) fq468-uart-rx-frame-pair-check)))
   :rule-classes nil))

(local
 (defthm fq468-uart-rx-previous-byte-check-covers-each-valid-index
   (implies (and (natp n) (natp previous) (< previous n) (fq468-uart-rx-check-previous-bytes n))
            (fq468-uart-rx-check-current-bytes 256 previous))
   :hints (("Goal" :induct (fq468-uart-rx-check-previous-bytes n)
            :in-theory (disable (tau-system) fq468-uart-rx-check-current-bytes)))
   :rule-classes nil))

(defthm fq468-uart-rx-a-framed-byte-reaches-the-same-idle-shape-with-its-own-decoded-value
  (let ((samples (fq468-uart-framed-character 2170 0 byte))
        (initial (fq468-uart-rx-between-characters previous)))
    (implies (and (or (null previous) (unsigned-byte-p 8 previous)) (unsigned-byte-p 8 byte))
             (and (equal (fq468-uart-rx-modeled-byte-events samples initial 0) (list (cons 2064 byte)))
                  (equal (fq468-uart-rx-modeled-last-registers samples initial)
                         (fq468-uart-rx-between-characters byte)))))
  :hints (("Goal"
           :use (fq468-uart-rx-check-covers-reset-and-all-previous-byte-values
                 (:instance fq468-uart-rx-current-byte-check-yields-a-pair-at-each-valid-index (n 256))
                 (:instance fq468-uart-rx-previous-byte-check-covers-each-valid-index (n 256)))
           :in-theory (e/d (fq468-uart-rx-frame-pair-check)
                           ((tau-system) fq468-uart-rx-check-current-bytes fq468-uart-rx-check-previous-bytes
                            fq468-uart-rx-modeled-byte-events fq468-uart-rx-modeled-last-registers
                            fq468-uart-framed-character fq468-uart-rx-between-characters))
           :do-not-induct t))
  :rule-classes nil)
