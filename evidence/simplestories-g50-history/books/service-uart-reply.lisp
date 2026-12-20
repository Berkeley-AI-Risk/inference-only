(in-package "SV")

(include-book "service-uart-events" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Sample the actual board pad, including each idle launch clock.
(defun fq684-uart-pads (n k outs)
  (if (zp n) nil
    (cons (fq684-uart-pin 'pad k outs)
          (fq684-uart-pads (1- n) (+ 2 k) outs))))

; Each byte uses one idle launch sample, then start, eight data bits
; (LSB first) and stop at 217 clocks each.
(defun fq684-uart-waveform (bytes)
  (if (endp bytes) nil
    (cons 1 (append (fq468-uart-framed-character 2170 0 (car bytes))
                    (fq684-uart-waveform (cdr bytes))))))

(local
 (defthm fq684-uart-tx-domain
   (let ((tx (fq684-uart-tx-at k outs)))
     (implies (fq684-uart-state-p (fq684-uart-at k outs))
              (and (or (equal (car tx) 0) (equal (car tx) 1))
                   (natp (nth 1 tx)) (<= (nth 1 tx) 9)
                   (natp (nth 2 tx)) (<= (nth 2 tx) 216))))
   :hints (("Goal"
            :in-theory (e/d (fq684-uart-state-p fq684-uart-at fq684-uart-tx-at
                             fq565-uart-with-command-token-defined-p fq565-uart-with-serializer-defined-p
                             fq565-uart-transmit-control-defined-p nth unsigned-byte-p integer-range-p)
                            ((tau-system)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-uart-countdown
   (implies (and (or (equal (car tx) 0) (equal (car tx) 1))
                 (natp (nth 1 tx)) (<= (nth 1 tx) 9)
                 (natp (nth 2 tx)) (<= (nth 2 tx) 216))
            (and (iff (equal (fq684-uart-remaining tx) 0) (equal (car tx) 0))
                 (implies (< 0 (fq684-uart-remaining tx))
                          (and (equal (car tx) 1)
                               (equal (fq684-uart-remaining (fq468-uart-tx-advance tx))
                                      (1- (fq684-uart-remaining tx)))))))
   :hints (("Goal" :in-theory (enable fq684-uart-remaining fq468-uart-tx-advance nth)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-uart-idle
   (let ((tx (fq684-uart-tx-at k outs)))
     (implies (and (fq684-uart-state-p (fq684-uart-at k outs))
                   (equal (fq684-uart-remaining tx) 0))
              (equal (car tx) 0)))
   :hints (("Goal" :use (fq684-uart-tx-domain
                         (:instance fq684-uart-countdown (tx (fq684-uart-tx-at k outs))))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-uart-count-at-launch
   (equal (fq684-uart-remaining (fq468-uart-tx-launched byte)) 2170)
   :hints (("Goal" :in-theory (enable fq684-uart-remaining fq468-uart-tx-launched nth)))
   :rule-classes nil))

(local
 (defthm fq684-uart-busy
   (let* ((outs (fq468-outputs envs initst))
          (tx (fq684-uart-tx-at k outs))
          (next (fq684-uart-tx-at (+ 2 k) outs)))
     (implies (and (fq684-uart-clock-p k envs outs)
                   (fq684-uart-state-p (fq684-uart-at k outs))
                   (< 0 (fq684-uart-remaining tx)))
              (and (fq684-uart-state-p (fq684-uart-at (+ 2 k) outs))
                   (equal (fq684-uart-queue-at (+ 2 k) outs) (fq684-uart-queue-at k outs))
                   (equal (fq684-uart-pin 'pad k outs) (fq468-uart-tx-pad tx))
                   (equal next (fq468-uart-tx-advance tx))
                   (equal (fq684-uart-remaining next) (1- (fq684-uart-remaining tx))))))
   :hints (("Goal" :use (fq684-uart-physical-events fq684-uart-live-step
                  (:instance fq684-uart-tx-domain (outs (fq468-outputs envs initst)))
                  (:instance fq684-uart-countdown (tx (fq684-uart-tx-at k (fq468-outputs envs initst)))))
            :in-theory (union-theories (theory 'minimal-theory) '(fq684-uart-events))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-uart-launch
   (let* ((outs (fq468-outputs envs initst))
          (q (fq684-uart-queue-at k outs))
          (next (fq684-uart-tx-at (+ 2 k) outs)))
     (implies (and (fq684-uart-clock-p k envs outs)
                   (fq684-uart-state-p (fq684-uart-at k outs))
                   (equal (car (fq684-uart-tx-at k outs)) 0)
                   (< 0 (car q)))
              (and (fq684-uart-state-p (fq684-uart-at (+ 2 k) outs))
                   (equal (fq684-uart-queue-at (+ 2 k) outs) (fq684-uart-pop q))
                   (equal (fq684-uart-pin 'pad k outs) 1)
                   (unsigned-byte-p 8 (cadr q))
                   (equal next (fq468-uart-tx-launched (cadr q)))
                   (equal (fq684-uart-remaining next) 2170))))
   :hints (("Goal" :use (fq684-uart-physical-events fq684-uart-live-step
                  (:instance fq684-uart-count-at-launch
                   (byte (cadr (fq684-uart-queue-at k (fq468-outputs envs initst))))))
            :in-theory (union-theories (theory 'minimal-theory) '(fq684-uart-events))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-uart-busy-window
   (let* ((outs (fq468-outputs envs initst))
          (tx (fq684-uart-tx-at k outs))
          (end (+ k (* 2 n))))
     (implies (and (natp k) (natp n)
                   (fq684-uart-window n k envs outs)
                   (fq684-uart-state-p (fq684-uart-at k outs))
                   (equal (fq684-uart-remaining tx) n))
              (and (fq684-uart-state-p (fq684-uart-at end outs))
                   (equal (fq684-uart-queue-at end outs) (fq684-uart-queue-at k outs))
                   (equal (car (fq684-uart-tx-at end outs)) 0)
                   (equal (fq684-uart-pads n k outs) (fq468-uart-modeled-pad n tx)))))
   :hints (("Goal"
            :induct (fq684-uart-window n k envs (fq468-outputs envs initst))
            :in-theory (e/d (fq468-uart-modeled-pad)
                             ((tau-system) fq468-outputs fq684-uart-clock-p fq684-uart-pin
                              fq684-uart-at fq684-uart-state-p fq684-uart-tx-at
                              fq684-uart-queue-at fq684-uart-remaining fq468-uart-tx-pad
                              fq468-uart-tx-advance))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2" :use fq684-uart-busy :do-not-induct t)
           ("Subgoal *1/1" :use (:instance fq684-uart-idle (outs (fq468-outputs envs initst)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-uart-character-check-applies-to-each-byte
   (implies (and (natp n) (fq468-uart-character-checks n) (natp byte) (< byte n))
            (equal (fq468-uart-modeled-pad 2170 (fq468-uart-tx-launched byte))
                   (fq468-uart-framed-character 2170 0 byte)))
   :hints (("Goal" :induct (fq468-uart-character-checks n)
            :in-theory (disable fq468-uart-modeled-pad fq468-uart-framed-character)))
   :rule-classes nil))

(local
 (defthm fq684-uart-byte-waveform
   (implies (unsigned-byte-p 8 byte)
            (equal (fq468-uart-modeled-pad 2170 (fq468-uart-tx-launched byte))
                   (fq468-uart-framed-character 2170 0 byte)))
   :hints (("Goal"
            :use (fq468-uart-all-256-characters-have-the-exact-2170-sample-waveform
                  (:instance fq684-uart-character-check-applies-to-each-byte (n 256)))
            :in-theory (disable fq468-uart-modeled-pad fq468-uart-framed-character
                                fq468-uart-character-checks)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-uart-split-window
  (implies (and (natp k) (natp n) (natp m)
                (fq684-uart-window (+ n m) k envs outs))
           (and (fq684-uart-window n k envs outs)
                (fq684-uart-window m (+ k (* 2 n)) envs outs)
                (equal (fq684-uart-pads (+ n m) k outs)
                       (append (fq684-uart-pads n k outs)
                               (fq684-uart-pads m (+ k (* 2 n)) outs)))))
  :hints (("Goal" :induct (fq684-uart-pads n k outs)
           :in-theory (disable (tau-system) fq684-uart-pin fq684-uart-clock-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :expand ((fq684-uart-window (+ n m) k envs outs)
                                   (fq684-uart-pads (+ n m) k outs))))
  :rule-classes nil)

(local
 (defthm fq684-uart-launch-sample
   (implies (fq684-uart-window 2171 k envs outs)
            (and (fq684-uart-clock-p k envs outs)
                 (fq684-uart-window 2170 (+ 2 k) envs outs)
                 (equal (fq684-uart-pads 2171 k outs)
                        (cons (fq684-uart-pin 'pad k outs)
                              (fq684-uart-pads 2170 (+ 2 k) outs)))))
   :hints (("Goal" :expand ((fq684-uart-window 2171 k envs outs)
                            (fq684-uart-pads 2171 k outs))
            :in-theory (disable (tau-system) fq684-uart-window fq684-uart-pads)
            :do-not-induct t))
   :rule-classes nil))

; No TX control or ready signal occurs in the window premise. An idle TX
; with a pending STEP byte launches it and consumes exactly 2171 samples.
(defthm fq684-uart-emit-byte
  (let* ((outs (fq468-outputs envs initst))
         (q (fq684-uart-queue-at k outs))
         (end (+ 4342 k)))
    (implies (and (natp k) (natp m)
                  (fq684-uart-window (+ 2171 m) k envs outs)
                  (fq684-uart-state-p (fq684-uart-at k outs))
                  (equal (car (fq684-uart-tx-at k outs)) 0)
                  (< 0 (car q)))
             (and (fq684-uart-window m end envs outs)
                  (fq684-uart-state-p (fq684-uart-at end outs))
                  (equal (fq684-uart-queue-at end outs) (fq684-uart-pop q))
                  (equal (car (fq684-uart-tx-at end outs)) 0)
                  (equal (fq684-uart-pads (+ 2171 m) k outs)
                         (cons 1 (append (fq468-uart-framed-character 2170 0 (cadr q))
                                         (fq684-uart-pads m end outs)))))))
  :hints (("Goal"
           :use ((:instance fq684-uart-split-window (n 2171) (outs (fq468-outputs envs initst)))
                 (:instance fq684-uart-launch-sample (outs (fq468-outputs envs initst)))
                 fq684-uart-launch
                 (:instance fq684-uart-busy-window (n 2170) (k (+ 2 k)))
                 (:instance fq684-uart-byte-waveform
                  (byte (cadr (fq684-uart-queue-at k (fq468-outputs envs initst))))))
           :in-theory (disable (tau-system) fq468-outputs fq684-uart-window fq684-uart-pads
                               fq468-uart-framed-character fq468-uart-modeled-pad unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-uart-zero-samples
   (equal (fq684-uart-pads 0 k outs) nil)
   :hints (("Goal" :expand (fq684-uart-pads 0 k outs)))))

; Unroll only five proved byte theorems. The lengths here are consequences
; of the exact decrement and launch rules proved against the guarded FSM.
(defthm fq684-uart-emit-step
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k)
                  (fq684-uart-window 10855 k envs outs)
                  (fq684-uart-state-p (fq684-uart-at k outs))
                  (equal (car (fq684-uart-tx-at k outs)) 0)
                  (equal (fq684-uart-queue-at k outs) (cons 5 (fq468-uart-step-frame token))))
             (and (equal (fq684-uart-pads 10855 k outs)
                         (fq684-uart-waveform (fq468-uart-step-frame token)))
                  (equal (car (fq684-uart-tx-at (+ 21710 k) outs)) 0)
                  (equal (fq684-uart-queue-at (+ 21710 k) outs) '(0 0 0 0 0 0)))))
  :hints (("Goal"
           :use ((:instance fq684-uart-emit-byte (m 8684))
                 (:instance fq684-uart-emit-byte (m 6513) (k (+ 4342 k)))
                 (:instance fq684-uart-emit-byte (m 4342) (k (+ 8684 k)))
                 (:instance fq684-uart-emit-byte (m 2171) (k (+ 13026 k)))
                 (:instance fq684-uart-emit-byte (m 0) (k (+ 17368 k))))
           :in-theory (e/d (fq684-uart-waveform fq468-uart-step-frame fq684-uart-pop nth)
                           ((tau-system) fq468-outputs fq684-uart-pads fq684-uart-window
                            fq468-uart-framed-character (:e fq468-uart-framed-character)
                            fq468-uart-token-crc))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-uart-captured-step-returns-its-token-over-uart
  (let* ((outs (fq468-outputs envs initst))
         (token (fq684-uart-pin 'generated-seen k outs))
         (frame (fq468-uart-step-frame token)))
    (implies (and (fq684-uart-history-p reset n k envs outs)
                  (fq684-uart-capture-p k outs)
                  (fq684-uart-window 10855 (+ 2 k) envs outs))
             (and (equal (fq684-uart-pads 10855 (+ 2 k) outs)
                         (fq684-uart-waveform frame))
                  (equal (fq468-uart-frame-token frame) token)
                  (equal (car (fq684-uart-tx-at (+ 21712 k) outs)) 0)
                  (equal (fq684-uart-queue-at (+ 21712 k) outs) '(0 0 0 0 0 0)))))
  :hints (("Goal"
           :use (fq684-uart-inputs-determine-every-command-and-serialized-bit
                 fq684-uart-step-wait-and-result-capture
                 fq684-uart-live-step
                 (:instance fq468-uart-step-frame-recovers-the-token
                  (token (fq684-uart-pin 'generated-seen k (fq468-outputs envs initst))))
                 (:instance fq684-uart-emit-step
                  (k (+ 2 k)) (token (fq684-uart-pin 'generated-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq684-uart-history-p fq684-uart-clock-p)
                           ((tau-system) fq468-outputs fq684-uart-window fq684-uart-pads
                            fq468-uart-rx-input-window fq684-uart-services fq684-uart-observed-trace
                            fq684-uart-trace fq684-uart-waveform fq468-uart-step-frame
                            fq468-clock unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
