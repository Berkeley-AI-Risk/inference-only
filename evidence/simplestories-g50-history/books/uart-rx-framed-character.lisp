(in-package "SV")

(include-book "uart-rx-pad-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-serial-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-uart-rx-advance (serial registers)
  (fq468-uart-rx-step (nth 0 registers) (nth 1 registers) (nth 2 registers) (nth 3 registers)
                      (nth 4 registers) (nth 6 registers) (nth 7 registers) serial))

(defund fq468-uart-rx-defined-state (registers)
  (and (unsigned-byte-p 2 (nth 0 registers))
       (unsigned-byte-p 8 (nth 1 registers))
       (unsigned-byte-p 3 (nth 2 registers))
       (unsigned-byte-p 8 (nth 3 registers))
       (unsigned-byte-p 8 (nth 4 registers))
       (unsigned-byte-p 1 (nth 6 registers))
       (unsigned-byte-p 1 (nth 7 registers))))

(local
 (defthm fq468-uart-rx-replacing-one-data-bit-keeps-the-byte-width
   (implies (and (unsigned-byte-p 3 ordinal) (unsigned-byte-p 8 shift) (unsigned-byte-p 1 sample))
            (unsigned-byte-p 8
              (logapp ordinal shift (logapp 1 sample (logtail (+ 1 ordinal) shift)))))
   :hints (("Goal"
            :use ((:instance bitops::unsigned-byte-p-of-logtail
                    (size1 (- 7 ordinal)) (size (+ 1 ordinal)) (i shift))
                  (:instance bitops::unsigned-byte-p-of-logapp
                    (size1 (- 8 ordinal)) (size 1) (i sample) (j (logtail (+ 1 ordinal) shift)))
                  (:instance bitops::unsigned-byte-p-of-logapp
                    (size1 8) (size ordinal) (i shift) (j (logapp 1 sample (logtail (+ 1 ordinal) shift)))))
            :in-theory (e/d (unsigned-byte-p integer-range-p)
                            ((tau-system) logtail logapp bitops::unsigned-byte-p-of-logtail
                             bitops::unsigned-byte-p-of-logapp))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-uart-rx-model-preserves-the-receiver-register-widths
  (implies (and (fq468-uart-rx-defined-state registers) (unsigned-byte-p 1 serial))
           (fq468-uart-rx-defined-state (fq468-uart-rx-advance serial registers)))
  :hints (("Goal"
           :use ((:instance fq468-uart-rx-replacing-one-data-bit-keeps-the-byte-width
                   (ordinal (nth 2 registers)) (shift (nth 3 registers)) (sample (nth 7 registers))))
           :in-theory (e/d (fq468-uart-rx-defined-state fq468-uart-rx-advance fq468-uart-rx-step
                            unsigned-byte-p integer-range-p nth)
                           ((tau-system) logapp logtail))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-uart-rx-modeled-byte-events (samples registers tick)
  (if (endp samples)
      nil
    (let* ((next (fq468-uart-rx-advance (car samples) registers))
           (event-tick (+ 1 tick))
           (later (fq468-uart-rx-modeled-byte-events (cdr samples) next event-tick)))
      (if (equal (nth 5 next) 1)
          (cons (cons event-tick (nth 4 next)) later)
        later))))

(defun fq468-uart-rx-framed-characters-check (n)
  (if (zp n)
      t
    (let ((byte (1- n)))
      (and (equal (fq468-uart-rx-modeled-byte-events
                   (fq468-uart-framed-character 2170 0 byte) '(0 0 0 0 0 0 1 1) 0)
                  (list (cons 2064 byte)))
           (fq468-uart-rx-framed-characters-check byte)))))

(local
 (defthm fq468-uart-rx-reference-check-enumerates-all-256-data-bytes
   (fq468-uart-rx-framed-characters-check 256)
   :hints (("Goal" :in-theory '((:executable-counterpart fq468-uart-rx-framed-characters-check))))
   :rule-classes nil))

(local
 (defthm fq468-uart-rx-reference-check-selects-any-enumerated-data-byte
   (implies (and (natp n) (fq468-uart-rx-framed-characters-check n) (natp byte) (< byte n))
            (equal (fq468-uart-rx-modeled-byte-events
                    (fq468-uart-framed-character 2170 0 byte) '(0 0 0 0 0 0 1 1) 0)
                   (list (cons 2064 byte))))
   :hints (("Goal" :induct (fq468-uart-rx-framed-characters-check n)
            :in-theory (disable fq468-uart-rx-modeled-byte-events fq468-uart-framed-character)))
   :rule-classes nil))

(defthm fq468-uart-rx-reference-decoder-accepts-one-byte-at-the-exact-stop-bit-sample
  (implies (unsigned-byte-p 8 byte)
           (equal (fq468-uart-rx-modeled-byte-events
                   (fq468-uart-framed-character 2170 0 byte) '(0 0 0 0 0 0 1 1) 0)
                  (list (cons 2064 byte))))
  :hints (("Goal"
           :use (fq468-uart-rx-reference-check-enumerates-all-256-data-bytes
                 (:instance fq468-uart-rx-reference-check-selects-any-enumerated-data-byte (n 256)))
           :in-theory (disable fq468-uart-rx-modeled-byte-events fq468-uart-framed-character
                               fq468-uart-rx-framed-characters-check)
           :do-not-induct t))
  :rule-classes nil)
