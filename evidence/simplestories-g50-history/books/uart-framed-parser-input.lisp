(in-package "SV")

(include-book "uart-rx-physical-frame-stream" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-rx-timed-parser" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))

(defun fq468-uart-framed-parser-gaps (bytes idle-clocks first)
  (if (endp bytes)
      nil
    (cons (+ first (nfix (car idle-clocks)))
          (fq468-uart-framed-parser-gaps (cdr bytes) (cdr idle-clocks) 2169))))

(defund fq468-uart-framed-parser-input (bytes idle-clocks previous prior envs outs)
  (let* ((waveform (fq468-uart-request-frame-pin-input bytes idle-clocks))
         (n (len waveform))
         (gaps (fq468-uart-framed-parser-gaps bytes idle-clocks 2063)))
    (and (natp prior)
         (fq468-uart-request-byte-list-p bytes)
         (or (null previous) (unsigned-byte-p 8 previous))
         (equal (fq468-uart-rx-state-at prior outs) (fq468-uart-rx-between-characters previous))
         (equal (fq468-uart-rx-input-window n prior envs) waveform)
         (fq468-uart-rx-input-contacts n prior envs outs)
         (fq468-uart-timed-parser-controls bytes gaps prior envs outs))))

(local
 (defthm fq468-uart-framed-character-length-is-its-clock-count
   (equal (len (fq468-uart-framed-character n offset byte)) (nfix n))
   :hints (("Goal" :induct (fq468-uart-framed-character n offset byte)))))

(local
 (defun fq468-uart-framed-parser-calendar-induction (bytes idle-clocks tick first)
   (if (endp bytes)
       (+ tick first)
     (fq468-uart-framed-parser-calendar-induction (cdr bytes) (cdr idle-clocks)
       (+ tick (nfix (car idle-clocks)) 2170) 2169))))

(local
 (defthm fq468-uart-framed-parser-gap-times-match-the-physical-frame-calendar
   (implies (and (integerp tick) (natp first))
            (equal (fq468-uart-request-frame-byte-calendar bytes idle-clocks tick)
                   (fq468-uart-timed-request-events bytes
                     (fq468-uart-framed-parser-gaps bytes idle-clocks first)
                     (+ tick (- 2063 first)))))
   :hints (("Goal" :induct (fq468-uart-framed-parser-calendar-induction bytes idle-clocks tick first)
            :in-theory (disable (tau-system))
            :do-not '(generalize eliminate-destructors)))))

(local
 (defthm fq468-uart-framed-parser-needs-no-clocks-after-the-last-byte-event
   (implies (natp first)
            (equal (+ (fq468-uart-timed-request-duration bytes
                        (fq468-uart-framed-parser-gaps bytes idle-clocks first))
                      (if (consp bytes) (- 2169 first) 0))
                   (len (fq468-uart-request-frame-pin-input bytes idle-clocks))))
   :hints (("Goal" :induct (fq468-uart-framed-parser-gaps bytes idle-clocks first)
            :in-theory (disable (tau-system) fq468-uart-framed-character acl2::repeat)
            :do-not '(generalize eliminate-destructors)))))

(local
 (defthm fq468-uart-framed-parser-duration-is-natural
   (natp (fq468-uart-timed-request-duration bytes gaps))
   :rule-classes :type-prescription))

(local
 (defun fq468-uart-framed-parser-event-duration-induction (bytes gaps tick)
   (if (endp bytes)
       tick
     (fq468-uart-framed-parser-event-duration-induction (cdr bytes) (cdr gaps)
       (+ 1 tick (nfix (car gaps)))))))

(local
 (defthm fq468-uart-timed-request-events-all-occur-by-the-calculated-end
   (implies (integerp tick)
            (equal (fq468-uart-rx-events-through (+ tick (fq468-uart-timed-request-duration bytes gaps))
                     (fq468-uart-timed-request-events bytes gaps tick))
                   (fq468-uart-timed-request-events bytes gaps tick)))
   :hints (("Goal" :induct (fq468-uart-framed-parser-event-duration-induction bytes gaps tick)
            :in-theory (disable (tau-system))
            :do-not '(generalize eliminate-destructors)))))

(defthm fq468-g50-physical-uart-frame-stream-qualifies-all-sampled-parser-byte-clocks
  (let* ((outs (fq468-outputs envs initst))
         (gaps (fq468-uart-framed-parser-gaps bytes idle-clocks 2063)))
    (implies (fq468-uart-framed-parser-input bytes idle-clocks previous prior envs outs)
             (fq468-uart-request-byte-prefix-clocks bytes gaps (+ 2 prior) envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-physical-uart-frame-stream-yields-the-reference-parser-byte-calendar
                   (k prior))
                 (:instance fq468-uart-framed-parser-gap-times-match-the-physical-frame-calendar
                   (tick 0) (first 2063))
                 (:instance fq468-uart-framed-parser-needs-no-clocks-after-the-last-byte-event
                   (first 2063))
                 (:instance fq468-g50-observed-uart-events-through-a-cut-match-the-shorter-sampled-window
                   (n (len (fq468-uart-request-frame-pin-input bytes idle-clocks))) (k prior) (tick 0)
                   (outs (fq468-outputs envs initst))
                   (left (fq468-uart-timed-request-duration bytes
                           (fq468-uart-framed-parser-gaps bytes idle-clocks 2063))))
                 (:instance fq468-uart-timed-request-events-all-occur-by-the-calculated-end
                   (tick 0) (gaps (fq468-uart-framed-parser-gaps bytes idle-clocks 2063)))
                 (:instance fq468-g50-observed-uart-calendar-qualifies-the-sampled-request-byte-clocks
                   (tick 0) (outs (fq468-outputs envs initst))
                   (gaps (fq468-uart-framed-parser-gaps bytes idle-clocks 2063))))
           :in-theory (e/d (fq468-uart-framed-parser-input)
                           ((tau-system) fq468-outputs fq468-uart-framed-parser-gaps
                            fq468-uart-request-byte-list-p fq468-uart-rx-state-at
                            fq468-uart-rx-between-characters fq468-uart-rx-input-window fq468-uart-rx-input-contacts
                            fq468-uart-request-frame-pin-input fq468-uart-request-frame-byte-calendar
                            fq468-uart-rx-observed-byte-events fq468-uart-rx-events-through
                            fq468-uart-timed-request-events fq468-uart-timed-request-duration
                            fq468-uart-timed-parser-controls fq468-uart-request-byte-prefix-clocks
                            fq468-uart-framed-parser-gap-times-match-the-physical-frame-calendar
                            fq468-uart-framed-parser-needs-no-clocks-after-the-last-byte-event
                            fq468-uart-timed-request-events-all-occur-by-the-calculated-end unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
