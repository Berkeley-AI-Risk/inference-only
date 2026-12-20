(in-package "SV")

(include-book "uart-rx-parser-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq565-uart-receive-mode-at (k outs)
  (list (fq468-uart-request-prefix-pin 'phase-seen k outs)
        (fq468-uart-request-prefix-pin 'pending-seen k outs)
        (fq468-uart-request-prefix-pin 'result-seen k outs)))

(defun fq565-uart-receive-mode-window (n k outs)
  (if (zp n)
      nil
    (cons (fq565-uart-receive-mode-at k outs)
          (fq565-uart-receive-mode-window (1- n) (+ 2 k) outs))))

(defund fq565-uart-request-prefix-advance (mode receiver request)
  (fq468-uart-request-prefix-step
   (first mode) (second mode) (third mode) (nth 5 receiver) (nth 4 receiver)
   (first request) (second request) (third request) (fourth request) (fifth request)))

; The bridge consumes the previous registered byte. Both abstract states
; advance once for each supplied pin sample, including cycles without a
; received byte and malformed byte streams.
(defun fq565-uart-receive-and-parse (samples modes receiver request)
  (if (endp samples)
      (list receiver request)
    (fq565-uart-receive-and-parse
     (cdr samples) (cdr modes)
     (fq468-uart-rx-advance (car samples) receiver)
     (fq565-uart-request-prefix-advance (car modes) receiver request))))

(defund fq565-uart-receiver-and-request-at (k outs)
  (list (fq468-uart-rx-state-at k outs)
        (fq468-uart-request-prefix-at k outs)))

(defund fq565-uart-receiver-and-request-defined-p (snapshot)
  (b* (((list receiver (list index crc opcode low high)) snapshot))
    (and (fq468-uart-rx-defined-state receiver)
         (unsigned-byte-p 1 (nth 5 receiver))
         (unsigned-byte-p 3 index)
         (unsigned-byte-p 8 crc) (unsigned-byte-p 8 opcode)
         (unsigned-byte-p 8 low) (unsigned-byte-p 8 high))))

(defund fq565-uart-parser-pad-clock (k envs outs)
  (b* (((list phase pending result) (fq565-uart-receive-mode-at k outs)))
    (and (fq468-uart-rx-samples-with-reset 1 k envs outs)
         (fq468-uart-request-prefix-sampled-clock 1 k envs outs)
         (unsigned-byte-p 1 (fq468-uart-rx-pad-input k envs))
         (unsigned-byte-p 3 phase) (unsigned-byte-p 1 pending) (unsigned-byte-p 1 result))))

(defun fq565-uart-parser-pad-window (n k envs outs)
  (if (zp n)
      t
    (and (fq565-uart-parser-pad-clock k envs outs)
         (fq565-uart-parser-pad-window (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq565-uart-crc-bits-have-byte-width
   (unsigned-byte-p 8 (fq468-uart-crc-bits n value))
   :hints (("Goal" :induct (fq468-uart-crc-bits n value)))))

(local
 (defthm fq565-uart-crc-byte-has-byte-width
   (unsigned-byte-p 8 (fq468-uart-crc-byte crc byte))
   :hints (("Goal" :in-theory (enable fq468-uart-crc-byte)))))

(local
 (defthm fq565-a-uart-receiver-advance-has-a-defined-valid-bit
   (unsigned-byte-p 1 (nth 5 (fq468-uart-rx-advance serial registers)))
   :hints (("Goal"
            :in-theory (e/d (fq468-uart-rx-advance fq468-uart-rx-step nth)
                             (logapp logtail))))))

(local
 (defthm fq565-uart-model-advance-preserves-the-receiver-and-parser-widths
   (b* (((list receiver (list index crc opcode low high)) snapshot))
     (implies (and (fq565-uart-receiver-and-request-defined-p snapshot)
                   (unsigned-byte-p 1 serial))
              (fq565-uart-receiver-and-request-defined-p
               (list (fq468-uart-rx-advance serial receiver)
                     (fq565-uart-request-prefix-advance mode receiver (list index crc opcode low high))))))
   :hints (("Goal"
            :use ((:instance fq468-uart-rx-model-preserves-the-receiver-register-widths
                    (registers (first snapshot))))
            :in-theory (e/d (fq565-uart-receiver-and-request-defined-p fq565-uart-request-prefix-advance
                             fq468-uart-request-prefix-step fq468-uart-rx-defined-state)
                            ((tau-system) fq468-uart-rx-advance))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-a-defined-clock-follows-the-receiver-and-request-model
   (let* ((outs (fq468-outputs envs initst))
          (snapshot (fq565-uart-receiver-and-request-at k outs))
          (next (fq565-uart-receiver-and-request-at (+ 2 k) outs))
          (serial (fq468-uart-rx-pad-input k envs))
          (mode (fq565-uart-receive-mode-at k outs)))
     (implies (and (fq565-uart-parser-pad-clock k envs outs)
                   (fq565-uart-receiver-and-request-defined-p snapshot))
              (and (equal next (list (fq468-uart-rx-advance serial (first snapshot))
                                     (fq565-uart-request-prefix-advance mode (first snapshot) (second snapshot))))
                   (fq565-uart-receiver-and-request-defined-p next))))
   :hints (("Goal"
            :use (fq468-g50-native-uart-receiver-advances-from-the-sampled-input-pin
                  fq468-g50-native-uart-request-prefix-follows-the-receiver-byte-on-the-actual-clock
                  (:instance fq468-g50-uart-parser-observes-the-physical-receivers-byte-and-valid-wires
                    (outs (fq468-outputs envs initst)))
                  (:instance fq565-uart-model-advance-preserves-the-receiver-and-parser-widths
                    (snapshot (fq565-uart-receiver-and-request-at k (fq468-outputs envs initst)))
                    (serial (fq468-uart-rx-pad-input k envs))
                    (mode (fq565-uart-receive-mode-at k (fq468-outputs envs initst)))))
            :in-theory (e/d (fq565-uart-parser-pad-clock fq565-uart-receive-mode-at
                             fq565-uart-receiver-and-request-at fq565-uart-receiver-and-request-defined-p
                             fq565-uart-request-prefix-advance fq468-uart-request-prefix-at
                             fq468-uart-rx-defined-state fq468-uart-rx-qualified-pad-clock
                             fq468-uart-request-prefix-live-clock)
                            ((tau-system) fq468-outputs fq468-uart-rx-state-at fq468-uart-rx-pad-input
                             fq468-uart-rx-advance fq468-uart-request-prefix-pin fq468-uart-request-prefix-step
                             fq468-uart-request-prefix-sampled-clock fq468-uart-rx-samples-with-reset))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-uart-request-history-follows-arbitrary-sampled-pad-bits
  (let* ((outs (fq468-outputs envs initst))
         (snapshot (fq565-uart-receiver-and-request-at k outs)))
    (implies (and (natp n) (natp k)
                  (fq565-uart-parser-pad-window n k envs outs)
                  (fq565-uart-receiver-and-request-defined-p snapshot))
             (let ((end (fq565-uart-receiver-and-request-at (+ k (* 2 n)) outs)))
               (and (fq565-uart-receiver-and-request-defined-p end)
                    (equal end (fq565-uart-receive-and-parse
                                (fq468-uart-rx-input-window n k envs)
                                (fq565-uart-receive-mode-window n k outs)
                                (first snapshot) (second snapshot)))))))
  :hints (("Goal"
           :induct (fq565-uart-parser-pad-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-uart-parser-pad-clock
                               fq565-uart-receiver-and-request-at fq565-uart-receive-mode-at
                               fq565-uart-receiver-and-request-defined-p fq565-uart-request-prefix-advance
                               fq468-uart-rx-advance fq468-uart-rx-pad-input)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :in-theory (enable fq565-uart-receiver-and-request-at))
          ("Subgoal *1/2"
           :use fq565-a-defined-clock-follows-the-receiver-and-request-model
           :do-not-induct t))
  :rule-classes nil)

(defthm fq565-g50-board-reset-derives-the-uart-prefix-from-its-sampled-pad-bits
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 reset)))
    (implies (and (natp n) (natp reset)
                  (fq468-uart-rx-samples-with-reset 0 reset envs outs)
                  (fq468-uart-request-prefix-sampled-clock 0 reset envs outs)
                  (fq565-uart-parser-pad-window n start envs outs))
             (let ((end (fq565-uart-receiver-and-request-at (+ start (* 2 n)) outs)))
               (and (fq565-uart-receiver-and-request-defined-p end)
                    (equal end (fq565-uart-receive-and-parse
                                (fq468-uart-rx-input-window n start envs)
                                (fq565-uart-receive-mode-window n start outs)
                                '(0 0 0 0 0 0 1 1) '(0 0 0 0 0)))))))
  :hints (("Goal"
           :use ((:instance fq565-g50-uart-request-history-follows-arbitrary-sampled-pad-bits (k (+ 2 reset)))
                 (:instance fq468-g50-sampled-reset-initializes-the-native-uart-receiver-history (k reset))
                 (:instance fq468-g50-sampled-reset-starts-with-an-empty-uart-request-prefix (k reset)))
           :in-theory (e/d (fq565-uart-receiver-and-request-at fq565-uart-receiver-and-request-defined-p
                            fq468-uart-rx-defined-state)
                           ((tau-system) fq468-outputs fq468-uart-rx-state-at fq468-uart-request-prefix-at
                            fq565-uart-parser-pad-window fq565-uart-receive-and-parse
                            fq468-uart-rx-input-window fq565-uart-receive-mode-window))
           :do-not-induct t))
  :rule-classes nil)
