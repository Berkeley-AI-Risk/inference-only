(in-package "SV")

(include-book "uart-packet-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The samples follow the launch edge. Each of the ten bits occupies 217
; clocks, starting with zero and ending with one. Data bits are LSB first.
(defund fq468-uart-tx-launched (byte)
  (list 1 0 216 (+ 512 (* 2 byte))))

(defund fq468-uart-tx-sample (tx k outs)
  (list (fq468-projection-tile-pin 'busy tx k outs)
        (fq468-projection-tile-pin 'ordinal tx k outs)
        (fq468-projection-tile-pin 'timer tx k outs)
        (fq468-projection-tile-pin 'shift tx k outs)))

(defund fq468-uart-tx-pad (registers)
  (if (equal (nth 0 registers) 1) (loghead 1 (nth 3 registers)) 1))

(defund fq468-uart-tx-advance (registers)
  (let ((ordinal (nth 1 registers)) (timer (nth 2 registers)) (shift (nth 3 registers)))
    (cond ((not (equal timer 0)) (list 1 ordinal (- timer 1) shift))
          ((equal ordinal 9) (list 0 ordinal 0 shift))
          (t (list 1 (+ ordinal 1) 216 (+ 512 (logtail 1 shift)))))))

(defund fq468-uart-tx-clock (tx k outs)
  (let ((registers (fq468-uart-tx-sample tx k outs)))
    (and (equal (fq468-projection-tile-pin 'reset-n tx k outs) 1)
         (equal (nth 0 registers) 1)
         (natp (nth 1 registers)) (<= (nth 1 registers) 9)
         (natp (nth 2 registers)) (<= (nth 2 registers) 216)
         (unsigned-byte-p 10 (nth 3 registers))
         (equal (fq468-projection-tile-pin 'pad tx k outs) (fq468-uart-tx-pad registers))
         (equal (fq468-uart-tx-sample tx (+ 2 k) outs) (fq468-uart-tx-advance registers)))))

(defun fq468-uart-tx-window (n k tx outs)
  (if (zp n)
      t
    (and (fq468-uart-tx-clock tx k outs)
         (fq468-uart-tx-window (1- n) (+ 2 k) tx outs))))

(defun fq468-uart-pad-window (n k tx outs)
  (if (zp n)
      nil
    (cons (fq468-projection-tile-pin 'pad tx k outs)
          (fq468-uart-pad-window (1- n) (+ 2 k) tx outs))))

(defun fq468-uart-modeled-pad (n registers)
  (if (zp n)
      nil
    (cons (fq468-uart-tx-pad registers)
          (fq468-uart-modeled-pad (1- n) (fq468-uart-tx-advance registers)))))

(defun fq468-uart-character-checks (n)
  (if (zp n)
      t
    (let ((byte (1- n)))
      (and (equal (fq468-uart-modeled-pad 2170 (fq468-uart-tx-launched byte))
                  (fq468-uart-framed-character 2170 0 byte))
           (fq468-uart-character-checks byte)))))

(defthm fq468-uart-all-256-characters-have-the-exact-2170-sample-waveform
  (fq468-uart-character-checks 256)
  :hints (("Goal" :in-theory '((:executable-counterpart fq468-uart-character-checks))))
  :rule-classes nil)

(local
 (defthm fq468-uart-character-check-applies-to-each-byte
   (implies (and (natp n) (fq468-uart-character-checks n) (natp byte) (< byte n))
            (equal (fq468-uart-modeled-pad 2170 (fq468-uart-tx-launched byte))
                   (fq468-uart-framed-character 2170 0 byte)))
   :hints (("Goal" :induct (fq468-uart-character-checks n)
            :in-theory (disable fq468-uart-modeled-pad fq468-uart-framed-character)))
   :rule-classes nil))

(defthm fq468-uart-observed-pad-follows-the-owned-transmitter-clock
  (implies (and (natp k) (natp n) (fq468-uart-tx-window n k tx outs))
           (equal (fq468-uart-pad-window n k tx outs)
                  (fq468-uart-modeled-pad n (fq468-uart-tx-sample tx k outs))))
  :hints (("Goal" :induct (fq468-uart-tx-window n k tx outs)
           :in-theory (e/d (fq468-uart-tx-clock)
                           (fq468-uart-tx-pad fq468-uart-tx-advance
                            fq468-uart-tx-sample))))
  :rule-classes nil)

(defthm fq468-uart-launched-byte-owns-the-full-2170-sample-pad-window
  (implies (and (natp k) (unsigned-byte-p 8 byte)
                (equal (fq468-uart-tx-sample tx k outs) (fq468-uart-tx-launched byte))
                (fq468-uart-tx-window 2170 k tx outs))
           (equal (fq468-uart-pad-window 2170 k tx outs)
                  (fq468-uart-framed-character 2170 0 byte)))
  :hints (("Goal"
           :use (fq468-uart-all-256-characters-have-the-exact-2170-sample-waveform
                 (:instance fq468-uart-character-check-applies-to-each-byte (n 256))
                 (:instance fq468-uart-observed-pad-follows-the-owned-transmitter-clock (n 2170)))
           :in-theory (disable fq468-uart-tx-window fq468-uart-pad-window fq468-uart-modeled-pad
                               fq468-uart-framed-character fq468-uart-character-checks)
           :do-not-induct t))
  :rule-classes nil)
