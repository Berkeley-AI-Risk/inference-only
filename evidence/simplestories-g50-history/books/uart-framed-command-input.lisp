(in-package "SV")

(include-book "uart-framed-parser-input" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-input-release" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-uart-framed-command-bytes (opcode low high)
  (list 165 opcode low high (fq468-uart-request-crc opcode low high)))

(defund fq468-uart-framed-command-crc-clock (opcode low high idle-clocks prior)
  (let ((gaps (fq468-uart-framed-parser-gaps
               (fq468-uart-framed-command-bytes opcode low high) idle-clocks 2063)))
    (+ (fq468-uart-request-byte-prefix-end (list 165 opcode low high) gaps (+ 2 prior))
       (* 2 (nth 4 gaps)))))

(defund fq468-uart-framed-command-from-release (opcode low high idle-clocks reset envs outs)
  (let* ((bytes (fq468-uart-framed-command-bytes opcode low high))
         (waveform (fq468-uart-request-frame-pin-input bytes idle-clocks))
         (n (len waveform))
         (prior (+ 2 reset))
         (gaps (fq468-uart-framed-parser-gaps bytes idle-clocks 2063)))
    (and (natp reset)
         (fq468-uart-input-release-clock reset envs outs)
         (fq468-uart-request-prefix-live-clock prior envs outs)
         (fq468-uart-request-byte-list-p bytes)
         (equal (fq468-uart-rx-input-window n prior envs) waveform)
         (fq468-uart-rx-input-contacts n prior envs outs)
         (fq468-uart-timed-parser-controls bytes gaps prior envs outs))))

(local
 (defthm fq468-uart-five-byte-prefix-clocks-include-the-four-byte-prefix-and-crc-clock
   (let* ((bytes (fq468-uart-framed-command-bytes opcode low high))
          (prefix (list 165 opcode low high))
          (start-wait (fq468-uart-request-byte-prefix-end prefix gaps k))
          (wait (nth 4 gaps)))
     (implies (and (natp k) (fq468-uart-request-byte-prefix-clocks bytes gaps k envs outs))
              (and (natp start-wait) (natp wait)
                   (fq468-uart-request-byte-prefix-clocks prefix gaps k envs outs)
                   (fq468-uart-request-gap-clocks wait start-wait envs outs)
                   (fq468-uart-request-accepts-byte-clock (fq468-uart-request-crc opcode low high)
                     (+ start-wait (* 2 wait)) envs outs))))
   :hints (("Goal" :in-theory (e/d (fq468-uart-framed-command-bytes)
                                   ((tau-system) fq468-uart-request-accepts-byte-clock
                                    fq468-uart-request-gap-clocks fq468-uart-request-crc))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-a-physical-request-has-the-modeled-fields-and-crc-at-its-final-byte
  (let* ((outs (fq468-outputs envs initst))
         (bytes (fq468-uart-framed-command-bytes opcode low high))
         (final (fq468-uart-framed-command-crc-clock opcode low high idle-clocks prior))
         (crc (fq468-uart-request-crc opcode low high)))
    (implies (and (fq468-uart-framed-parser-input bytes idle-clocks previous prior envs outs)
                  (equal (car (fq468-uart-request-prefix-at (+ 2 prior) outs)) 0))
             (and (equal (fq468-uart-request-prefix-at final outs) (list 4 crc opcode low high))
                  (fq468-uart-request-accepts-byte-clock crc final envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-physical-uart-frame-stream-qualifies-all-sampled-parser-byte-clocks
                   (bytes (fq468-uart-framed-command-bytes opcode low high)))
                 (:instance fq468-uart-five-byte-prefix-clocks-include-the-four-byte-prefix-and-crc-clock
                   (k (+ 2 prior)) (outs (fq468-outputs envs initst))
                   (gaps (fq468-uart-framed-parser-gaps
                          (fq468-uart-framed-command-bytes opcode low high) idle-clocks 2063)))
                 (:instance fq468-g50-the-four-request-bytes-install-the-opcode-payload-and-reference-crc
                   (k (+ 2 prior))
                   (gaps (fq468-uart-framed-parser-gaps
                          (fq468-uart-framed-command-bytes opcode low high) idle-clocks 2063)))
                 (:instance fq468-g50-the-uart-request-prefix-survives-arbitrary-qualified-gaps-between-bytes
                   (k (fq468-uart-request-byte-prefix-end (list 165 opcode low high)
                        (fq468-uart-framed-parser-gaps
                         (fq468-uart-framed-command-bytes opcode low high) idle-clocks 2063) (+ 2 prior)))
                   (n (nth 4 (fq468-uart-framed-parser-gaps
                              (fq468-uart-framed-command-bytes opcode low high) idle-clocks 2063)))))
           :in-theory (e/d (fq468-uart-framed-command-crc-clock fq468-uart-framed-parser-input)
                           ((tau-system) fq468-outputs fq468-uart-framed-command-bytes fq468-uart-framed-parser-gaps
                            fq468-uart-request-byte-prefix-clocks fq468-uart-request-byte-prefix-end
                            fq468-uart-request-prefix-at fq468-uart-rx-state-at fq468-uart-rx-between-characters
                            fq468-uart-rx-input-window fq468-uart-rx-input-contacts fq468-uart-request-frame-pin-input
                            fq468-uart-timed-parser-controls fq468-uart-request-byte-list-p
                            fq468-uart-request-gap-clocks fq468-uart-request-accepts-byte-clock
                            fq468-uart-request-crc unsigned-byte-p nth))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-a-physical-request-from-reset-has-the-modeled-fields-and-crc-at-its-final-byte
  (let* ((outs (fq468-outputs envs initst))
         (final (fq468-uart-framed-command-crc-clock opcode low high idle-clocks (+ 2 reset)))
         (crc (fq468-uart-request-crc opcode low high)))
    (implies (fq468-uart-framed-command-from-release opcode low high idle-clocks reset envs outs)
             (and (equal (fq468-uart-request-prefix-at final outs) (list 4 crc opcode low high))
                  (fq468-uart-request-accepts-byte-clock crc final envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-a-physical-request-has-the-modeled-fields-and-crc-at-its-final-byte
                   (prior (+ 2 reset)) (previous nil))
                 (:instance fq468-g50-the-receiver-and-parser-share-a-live-reset-release-boundary (k reset))
                 (:instance fq468-g50-the-empty-uart-prefix-survives-the-first-live-receiver-clock (k reset)))
           :in-theory (e/d (fq468-uart-framed-command-from-release fq468-uart-framed-parser-input
                            (:e fq468-uart-rx-between-characters))
                           ((tau-system) fq468-outputs fq468-uart-framed-command-bytes fq468-uart-framed-parser-gaps
                            fq468-uart-request-byte-list-p fq468-uart-rx-state-at fq468-uart-input-release-clock
                            fq468-uart-request-prefix-live-clock fq468-uart-request-prefix-at
                            fq468-uart-rx-input-window fq468-uart-rx-input-contacts fq468-uart-request-frame-pin-input
                            fq468-uart-timed-parser-controls fq468-uart-framed-command-crc-clock
                            fq468-uart-request-accepts-byte-clock fq468-uart-request-crc))
           :do-not-induct t))
  :rule-classes nil)
