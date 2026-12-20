(in-package "SV")

(include-book "uart-rx-character-continuation" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-rx-pad-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))

(defun fq468-uart-request-frame-pin-input (bytes idle-clocks)
  (if (endp bytes)
      nil
    (append (acl2::repeat (nfix (car idle-clocks)) 1)
            (fq468-uart-framed-character 2170 0 (car bytes))
            (fq468-uart-request-frame-pin-input (cdr bytes) (cdr idle-clocks)))))

(defun fq468-uart-request-frame-byte-calendar (bytes idle-clocks tick)
  (if (endp bytes)
      nil
    (let ((start (+ tick (nfix (car idle-clocks)))))
      (cons (cons (+ start 2064) (car bytes))
            (fq468-uart-request-frame-byte-calendar (cdr bytes) (cdr idle-clocks) (+ start 2170))))))

(defun fq468-uart-request-byte-list-p (bytes)
  (if (endp bytes)
      (null bytes)
    (and (unsigned-byte-p 8 (car bytes)) (fq468-uart-request-byte-list-p (cdr bytes)))))

(local
 (defthm fq468-uart-model-events-concatenate-at-the-modeled-boundary
   (implies (integerp tick)
            (equal (fq468-uart-rx-modeled-byte-events (append left right) registers tick)
                   (append (fq468-uart-rx-modeled-byte-events left registers tick)
                           (fq468-uart-rx-modeled-byte-events right
                             (fq468-uart-rx-modeled-last-registers left registers) (+ tick (len left))))))
   :hints (("Goal" :induct (fq468-uart-rx-modeled-byte-events left registers tick)
            :in-theory (disable (tau-system) fq468-uart-rx-advance nth)))
   :rule-classes nil))

(local
 (defun fq468-uart-rx-shift-byte-times (shift events)
   (if (endp events)
       nil
     (cons (cons (+ shift (caar events)) (cdar events))
           (fq468-uart-rx-shift-byte-times shift (cdr events))))))

(local
 (defthm fq468-uart-model-event-indexes-translate-with-the-time-origin
   (implies (and (integerp tick) (integerp shift))
            (equal (fq468-uart-rx-modeled-byte-events samples registers (+ tick shift))
                   (fq468-uart-rx-shift-byte-times shift (fq468-uart-rx-modeled-byte-events samples registers tick))))
   :hints (("Goal" :induct (fq468-uart-rx-modeled-byte-events samples registers tick)
            :in-theory (disable (tau-system) fq468-uart-rx-advance nth)))
   :rule-classes nil))

(local
 (defthm fq468-uart-model-one-mark-keeps-the-boundary-with-no-valid-pulse
   (let ((registers (fq468-uart-rx-between-characters previous)))
     (and (equal (fq468-uart-rx-advance 1 registers) registers)
          (equal (nth 5 registers) 0)))
   :hints (("Goal" :in-theory (enable fq468-uart-rx-between-characters fq468-uart-rx-advance fq468-uart-rx-step nth)))
   :rule-classes nil))

(local
 (defun fq468-uart-model-idle-advance-induction (gap tick)
   (if (zp gap)
       tick
     (fq468-uart-model-idle-advance-induction (1- gap) (+ 1 tick)))))

(local
 (defthm fq468-uart-model-idle-mark-holds-a-character-boundary-and-has-no-events
   (let ((registers (fq468-uart-rx-between-characters previous)))
     (implies (natp gap)
              (and (equal (fq468-uart-rx-modeled-last-registers (acl2::repeat gap 1) registers) registers)
                   (not (fq468-uart-rx-modeled-byte-events (acl2::repeat gap 1) registers tick)))))
   :hints (("Goal" :induct (fq468-uart-model-idle-advance-induction gap tick)
            :in-theory (e/d (acl2::repeat)
                            ((tau-system) fq468-uart-rx-between-characters fq468-uart-rx-advance nth))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use fq468-uart-model-one-mark-keeps-the-boundary-with-no-valid-pulse
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-uart-reference-character-counts-its-supplied-clocks
   (equal (len (fq468-uart-framed-character n offset byte)) (nfix n))
   :hints (("Goal" :induct (fq468-uart-framed-character n offset byte)))))

(local
 (defun fq468-uart-frame-stream-induction (bytes idle-clocks tick previous)
   (if (endp bytes)
       (list idle-clocks tick previous)
     (fq468-uart-frame-stream-induction (cdr bytes) (cdr idle-clocks)
       (+ tick (nfix (car idle-clocks)) 2170) (car bytes)))))

(defthm fq468-uart-rx-model-decodes-the-entire-framed-byte-stream-at-the-reference-clocks
  (implies (and (fq468-uart-request-byte-list-p bytes) (integerp tick)
                (or (null previous) (unsigned-byte-p 8 previous)))
           (equal (fq468-uart-rx-modeled-byte-events (fq468-uart-request-frame-pin-input bytes idle-clocks)
                    (fq468-uart-rx-between-characters previous) tick)
                  (fq468-uart-request-frame-byte-calendar bytes idle-clocks tick)))
  :hints (("Goal" :induct (fq468-uart-frame-stream-induction bytes idle-clocks tick previous)
           :in-theory (disable (tau-system) fq468-uart-framed-character fq468-uart-rx-modeled-byte-events
                               fq468-uart-rx-modeled-last-registers fq468-uart-rx-between-characters
                               acl2::repeat unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :in-theory (enable fq468-uart-rx-modeled-byte-events))
          ("Subgoal *1/2"
           :use ((:instance fq468-uart-model-events-concatenate-at-the-modeled-boundary
                   (left (acl2::repeat (nfix (car idle-clocks)) 1))
                   (right (append (fq468-uart-framed-character 2170 0 (car bytes))
                                  (fq468-uart-request-frame-pin-input (cdr bytes) (cdr idle-clocks))))
                   (registers (fq468-uart-rx-between-characters previous)))
                 (:instance fq468-uart-model-events-concatenate-at-the-modeled-boundary
                   (left (fq468-uart-framed-character 2170 0 (car bytes)))
                   (right (fq468-uart-request-frame-pin-input (cdr bytes) (cdr idle-clocks)))
                   (registers (fq468-uart-rx-between-characters previous))
                   (tick (+ tick (nfix (car idle-clocks)))))
                 (:instance fq468-uart-model-idle-mark-holds-a-character-boundary-and-has-no-events
                   (gap (nfix (car idle-clocks))))
                 (:instance fq468-uart-rx-a-framed-byte-reaches-the-same-idle-shape-with-its-own-decoded-value
                   (byte (car bytes)))
                 (:instance fq468-uart-model-event-indexes-translate-with-the-time-origin
                   (samples (fq468-uart-framed-character 2170 0 (car bytes)))
                   (registers (fq468-uart-rx-between-characters previous))
                   (tick 0) (shift (+ tick (nfix (car idle-clocks))))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-physical-uart-frame-stream-yields-the-reference-parser-byte-calendar
  (let* ((outs (fq468-outputs envs initst))
         (waveform (fq468-uart-request-frame-pin-input bytes idle-clocks))
         (n (len waveform)))
    (implies (and (fq468-uart-request-byte-list-p bytes)
                  (or (null previous) (unsigned-byte-p 8 previous))
                  (equal (fq468-uart-rx-state-at k outs) (fq468-uart-rx-between-characters previous))
                  (equal (fq468-uart-rx-input-window n k envs) waveform)
                  (fq468-uart-rx-input-contacts n k envs outs))
             (equal (fq468-uart-rx-observed-byte-events n k 0 outs)
                    (fq468-uart-request-frame-byte-calendar bytes idle-clocks 0))))
  :hints (("Goal"
           :use ((:instance fq468-uart-rx-model-decodes-the-entire-framed-byte-stream-at-the-reference-clocks (tick 0))
                 (:instance fq468-g50-native-uart-input-contacts-preserve-defined-receiver-registers
                   (n (len (fq468-uart-request-frame-pin-input bytes idle-clocks))))
                 (:instance fq468-g50-uart-bridge-byte-events-follow-the-actual-pad-input-history
                   (n (len (fq468-uart-request-frame-pin-input bytes idle-clocks))) (tick 0)))
           :in-theory (e/d (fq468-uart-rx-defined-state fq468-uart-rx-between-characters nth)
                           ((tau-system) fq468-outputs fq468-uart-rx-state-at fq468-uart-request-byte-list-p
                            fq468-uart-rx-input-window fq468-uart-rx-input-contacts fq468-uart-rx-qualified-pad-window
                            fq468-uart-rx-observed-byte-events fq468-uart-rx-modeled-byte-events
                            fq468-uart-request-frame-pin-input fq468-uart-request-frame-byte-calendar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
