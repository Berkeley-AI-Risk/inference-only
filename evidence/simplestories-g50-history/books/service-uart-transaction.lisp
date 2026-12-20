(in-package "SV")

(include-book "service-uart-safety" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "service-uart-reset" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Histories share their clock and their actual board outputs. The first
; two edges hold reset through the rises, followed by an arbitrary number
; of UART clocks. This definition imposes no condition on commands or data.
(defund fq684-history (reset n envs outs)
  (let ((k (fq684-time reset n)))
    (and (posp n)
         (fq684-ram-from-reset-p reset n k envs outs)
         (fq684-uart-history-p (+ 2 reset) (1- n) k envs outs))))

; Interpret the service list from boot, independently of RAM and its count.
; Index 1 is the first sample after the board releases the UART.
(defun fq684-service (reset n envs outs)
  (if (zp (1- n))
      nil
    (let* ((i (1- n)) (k (fq684-time reset i))
           (cmd (fq684-uart-decision (+ 2 reset) (1- i) k envs outs)))
      (fq684-next-list (fq684-service reset i envs outs) cmd k outs))))

(defthm fq684-shorter-history
  (let ((k (fq684-time reset (1- n))))
    (implies (and (fq684-history reset n envs outs) (< 1 n))
             (and (fq684-history reset (1- n) envs outs)
                  (fq684-ram-clock-p k envs outs))))
  :hints (("Goal"
           :use (fq684-qualified-shorter-prefix
                 (:instance fq684-uart-history-prefix (reset (+ 2 reset))
                            (n (1- n)) (k (fq684-time reset n)) (i (+ -2 n))))
           :in-theory (e/d (fq684-history fq684-time) ((tau-system)))
           :do-not-induct t))
  :rule-classes nil)


(defthm fq684-g50-service-from-reset
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq684-history reset n envs outs)
             (equal (fq684-tape reset n outs) (fq684-service reset n envs outs))))
  :hints (("Goal" :induct (fq684-service reset n envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq684-shorter-history (outs (fq468-outputs envs initst)))
                 (:instance fq684-g50-command-list-advance (n (1- n))))
           :expand (fq684-service reset n envs (fq468-outputs envs initst))
           :in-theory (e/d (fq684-history) ((tau-system) fq468-outputs))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use fq684-g50-boot-tape-is-empty
           :in-theory (e/d (fq684-history) ((tau-system) fq468-outputs))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-g50-physical-tape-refines-service
  (let* ((outs (fq468-outputs envs initst))
         (k (fq684-time reset n))
         (xs (fq684-service reset n envs outs)))
    (implies (and (fq684-history reset n envs outs) (natp slot) (< slot 2049))
             (and (equal (fq676-pin 'tape-seen k outs) (len xs))
                  (implies (< slot (len xs))
                           (and (unsigned-byte-p 12 (nth slot xs))
                                (equal (fq468-tape-watched-word slot k outs) (nth slot xs)))))))
  :hints (("Goal"
           :use (fq684-g50-service-from-reset
                 (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                            (end (fq684-time reset n))))
           :in-theory (union-theories (theory 'minimal-theory) '(fq684-history fq684-tape))
           :do-not-induct t))
  :rule-classes nil)


(defthm fq684-history-prefix
  (implies (and (fq684-history reset n envs outs) (posp i) (<= i n))
           (fq684-history reset i envs outs))
  :hints (("Goal"
           :use ((:instance fq684-ram-window-split (n i) (m (- n i)) (k (+ 2 reset)))
                 (:instance fq684-uart-history-prefix (reset (+ 2 reset))
                            (n (1- n)) (k (fq684-time reset n)) (i (1- i))))
           :in-theory (e/d (fq684-history fq684-ram-from-reset-p fq684-time)
                           ((tau-system) fq684-ram-window))
           :do-not-induct t))
  :rule-classes nil)

; A STEP still running with a waiting bridge has its own RX-derived
; opening clock. No replay or service at an earlier clock is presumed.
(defthm fq684-g50-owned-opening
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n))
         (rec (fq684-transcript reset n outs)) (i (nth 0 rec))
         (start (fq684-time reset i)))
    (implies (and (fq684-history reset n envs outs)
                  (fq684-active k outs) (fq684-uart-pending-p k outs))
             (and (posp i) (< i n)
                  (fq684-uart-step-accepted-p start outs)
                  (equal (nth 1 (fq684-uart-decision (+ 2 reset) (1- i) start envs outs)) 1)
                  (equal (fq676-pin 'phase-seen start outs) 0)
                  (equal (fq676-pin 'phase-seen (+ 2 start) outs) 1)
                  (equal (nth 1 rec) (fq676-pin 'committed-seen start outs))
                  (equal (nth 2 rec) (fq684-service reset i envs outs)))))
  :hints (("Goal"
           :use (fq684-uart-pending-has-accepted-origin
                 fq684-g50-transcript-through-every-prefix
                 (:instance fq684-history-prefix (outs (fq468-outputs envs initst))
                            (i (nth 0 (fq684-transcript reset n (fq468-outputs envs initst)))))
                 (:instance fq684-g50-service-from-reset
                            (n (nth 0 (fq684-transcript reset n (fq468-outputs envs initst))))))
           :in-theory (e/d (fq684-history fq684-tracked fq684-opened)
                           ((tau-system) fq468-outputs fq684-service fq684-transcript nth))
           :do-not-induct t))
  :rule-classes nil)
