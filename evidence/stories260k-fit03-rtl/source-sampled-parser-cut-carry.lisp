(in-package "SV")
(include-book "source-parser-contact-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-field-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sample-response-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-parser-inputs-defined-at-clock-p (pre)
  (let ((rst (s260-pin "rst_n" pre))
        (valid (s260-pin "rx_valid" pre))
        (sending (s260-pin "sending" pre))
        (index (s260-pin "rx_index" pre))
        (opcode (s260-pin "opcode" pre))
        (lo (s260-pin "low_byte" pre))
        (hi (s260-pin "high_byte" pre))
        (crc (s260-pin "checksum" pre))
        (rx (s260-pin "rx_byte" pre))
        (wait (s260-pin "wait_clocks" pre))
        (length (s260-pin "length" pre))
        (core-busy (s260-pin "core_busy" pre))
        (sampler-busy (s260-pin "sample_busy" pre))
        (done (s260-pin "done" pre))
        (winner (s260-pin "winner" pre))
        (pending (s260-pin "pending_seed" pre))
        (cached (s260-pin "cached" pre)))
    (and (bitp rst) (bitp valid) (bitp sending)
         (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
         (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
         (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait) (<= wait 9359)
         (unsigned-byte-p 8 length) (bitp core-busy) (bitp sampler-busy) (bitp done)
         (unsigned-byte-p 9 (4vec->upper winner)) (unsigned-byte-p 9 (4vec->lower winner))
         (unsigned-byte-p 128 (4vec->upper pending)) (unsigned-byte-p 128 (4vec->lower pending))
         (unsigned-byte-p 8 cached)
         (implies (equal sending 1) (equal index 0)))))

; A single list relates the compiled register and packet cuts to the
; named wires read by the parser invariant.
(local (defund s03-parser-physical-input-words (pre)
  (list (s260-pin "rst_n" pre) (s260-pin "rx_valid" pre) (s260-pin "sending" pre) (s260-pin "rx_index" pre)
        (s260-pin "opcode" pre) (s260-pin "low_byte" pre) (s260-pin "high_byte" pre) (s260-pin "checksum" pre)
        (s260-pin "rx_byte" pre) (s260-pin "wait_clocks" pre) (s260-pin "length" pre) (s260-pin "core_busy" pre)
        (s260-pin "sample_busy" pre) (s260-pin "done" pre) (s260-pin "winner" pre) (s260-pin "pending_seed" pre) (s260-pin "cached" pre))))

(local (defthmd s03-the-observed-parser-input-vector-reads-the-exact-physical-pins
  (equal (s03-measured-paths *s03-parser-input-and-state-paths* pre)
         (s03-parser-physical-input-words pre))
  :hints (("Goal"
           :in-theory (union-theories '(s03-parser-physical-input-words s03-measured-paths s260-pin
                                        car-cons cdr-cons (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-parser-next-register-cut-uses-the-declared-input-vector
  (equal (s03-update-observed-parser-state (list rst valid sending index opcode lo hi crc rx
                                                     wait length core-busy sampler-busy done winner pending cached))
         (s03-parser-register-next rst valid sending index opcode lo hi crc rx wait
                                   length core-busy sampler-busy done winner pending cached))
  :hints (("Goal"
           :in-theory (union-theories '(s03-update-observed-parser-state s03-parser-register-next
                                        (:e append))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-packet-control-cut-agrees-with-the-full-parser-input-list
  (equal (s03-packet-observed-control-values (s03-measured-paths *s03-packet-inputs* pre))
         (s03-packet-interface (s260-pin "rst_n" pre) (s260-pin "rx_valid" pre) (s260-pin "sending" pre)
                               (s260-pin "rx_index" pre) (s260-pin "opcode" pre) (s260-pin "low_byte" pre)
                               (s260-pin "high_byte" pre) (s260-pin "checksum" pre) (s260-pin "rx_byte" pre)
                               (s260-pin "wait_clocks" pre) (s260-pin "length" pre) (s260-pin "core_busy" pre)
                               (s260-pin "sample_busy" pre) (s260-pin "done" pre) (s260-pin "winner" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observed-control-values s03-packet-interface
                                        s03-measured-paths s260-pin car-cons cdr-cons
                                        (:e endp) (:e svar) (:e append))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-sampled-pin-is-its-complete-four-state-word
  (let ((word (s260-pin path pre)))
    (equal (4vec (4vec->upper word) (4vec->lower word)) word))
  :hints (("Goal"
           :use ((:instance 4vec-elim (x (s260-pin path pre))))
           :in-theory (enable s260-pin)))))

(local (defthmd s03-the-response-bit-in-the-observer-vector-is-the-actual-wire
  (equal (nth 5 (s03-measured-paths *s03-packet-output-paths* pre))
         (s260-pin "respond" pre))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-exact-clocked-parser-probes-keep-defined-fields-and-the-settings-deadline
  (b* (((mv & pre post) (s03-source-edge env))
       (words (s03-measured-paths *s03-parser-output-state-paths* post)))
    (implies (s03-parser-inputs-defined-at-clock-p pre)
      (and (unsigned-byte-p 5 (nth 0 words))
           (unsigned-byte-p 8 (nth 1 words)) (unsigned-byte-p 8 (nth 2 words))
           (unsigned-byte-p 8 (nth 3 words)) (unsigned-byte-p 8 (nth 4 words))
           (unsigned-byte-p 14 (nth 5 words)) (<= (nth 5 words) 9359)
           (implies (or (equal (s260-pin "sending" pre) 1) (equal (s260-pin "respond" pre) 1))
                    (equal (nth 0 words) 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-registers-step-from-the-observed-source-inputs
                 stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state
                 (:instance stories260k-fit03-the-physical-parser-register-cut-keeps-defined-fields-and-a-bounded-deadline
                            (rst (s260-pin "rst_n" (mv-nth 1 (s03-source-edge env))))
                            (valid (s260-pin "rx_valid" (mv-nth 1 (s03-source-edge env))))
                            (sending (s260-pin "sending" (mv-nth 1 (s03-source-edge env))))
                            (index (s260-pin "rx_index" (mv-nth 1 (s03-source-edge env))))
                            (opcode (s260-pin "opcode" (mv-nth 1 (s03-source-edge env))))
                            (lo (s260-pin "low_byte" (mv-nth 1 (s03-source-edge env))))
                            (hi (s260-pin "high_byte" (mv-nth 1 (s03-source-edge env))))
                            (crc (s260-pin "checksum" (mv-nth 1 (s03-source-edge env))))
                            (rx (s260-pin "rx_byte" (mv-nth 1 (s03-source-edge env))))
                            (wait (s260-pin "wait_clocks" (mv-nth 1 (s03-source-edge env))))
                            (length (s260-pin "length" (mv-nth 1 (s03-source-edge env))))
                            (core-busy (s260-pin "core_busy" (mv-nth 1 (s03-source-edge env))))
                            (sampler-busy (s260-pin "sample_busy" (mv-nth 1 (s03-source-edge env))))
                            (done (s260-pin "done" (mv-nth 1 (s03-source-edge env))))
                            (cached (s260-pin "cached" (mv-nth 1 (s03-source-edge env))))
                            (winner-upper (4vec->upper (s260-pin "winner" (mv-nth 1 (s03-source-edge env)))))
                            (seed-upper (4vec->upper (s260-pin "pending_seed" (mv-nth 1 (s03-source-edge env)))))
                            (winner-lower (4vec->lower (s260-pin "winner" (mv-nth 1 (s03-source-edge env)))))
                            (seed-lower (4vec->lower (s260-pin "pending_seed" (mv-nth 1 (s03-source-edge env)))))))
           :in-theory (union-theories '(s03-parser-inputs-defined-at-clock-p
                                        s03-parser-physical-input-words
                                        s03-the-observed-parser-input-vector-reads-the-exact-physical-pins
                                        s03-the-parser-next-register-cut-uses-the-declared-input-vector
                                        s03-the-packet-control-cut-agrees-with-the-full-parser-input-list
                                        s03-a-sampled-pin-is-its-complete-four-state-word
                                        s03-the-response-bit-in-the-observer-vector-is-the-actual-wire
                                        (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
