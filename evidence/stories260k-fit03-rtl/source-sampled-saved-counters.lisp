(in-package "SV")
(include-book "source-sampled-counter-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-cut-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-counter-cut-input-vector-is-the-measured-parser-and-counter-bus
  (equal (s03-measured-paths *s03-parser-input-and-state-paths* pre)
         (list (s260-pin "rst_n" pre) (s260-pin "rx_valid" pre) (s260-pin "sending" pre)
               (s260-pin "rx_index" pre) (s260-pin "opcode" pre) (s260-pin "low_byte" pre)
               (s260-pin "high_byte" pre) (s260-pin "checksum" pre) (s260-pin "rx_byte" pre)
               (s260-pin "wait_clocks" pre) (s260-pin "length" pre) (s260-pin "core_busy" pre)
               (s260-pin "sample_busy" pre) (s260-pin "done" pre) (s260-pin "winner" pre)
               (s260-pin "pending_seed" pre) (s260-pin "cached" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons
                                        (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-two-saved-counter-contacts-are-the-last-parser-snapshot-words
  (let ((words (s03-measured-paths *s03-parser-and-counter-paths* sample)))
    (equal (s03-measured-paths *s03-tape-counter-state-paths* sample)
           (list (nth 6 words) (nth 7 words))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-next-saved-tape-counts-follow-the-physical-reset-clear-done-and-append-contacts
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       (length (s260-pin "length" pre))
       (commands (s03-measured-paths *s03-packet-output-paths* pre))
       (saved (s03-saved-parser-and-counters next)))
    (implies (and (s03-parser-inputs-defined-at-clock-p pre) (< length 255))
      (equal (list (nth 6 saved) (nth 7 saved))
             (s03-reference-tape-counter-clock
              (s260-pin "rst_n" pre) (nth 1 commands) (s260-pin "done" pre)
              (nth 2 commands) length (s260-pin "cached" pre)))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                 (:instance s03-the-two-saved-counter-contacts-are-the-last-parser-snapshot-words
                            (sample (mv-nth 2 (s03-configured-source-edge prior pins common))))
                 (:instance s03-the-counter-cut-input-vector-is-the-measured-parser-and-counter-bus
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 (:instance s03-measured-tape-extent-and-cache-counters-follow-the-control-priorities-with-four-state-payloads
                            (env (s03-source-edge-environment prior pins common))
                            (rst (s260-pin "rst_n" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (valid (s260-pin "rx_valid" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (sending (s260-pin "sending" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (index (s260-pin "rx_index" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (opcode (s260-pin "opcode" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (lo (s260-pin "low_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (hi (s260-pin "high_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (crc (s260-pin "checksum" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (rx (s260-pin "rx_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (wait (s260-pin "wait_clocks" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (length (s260-pin "length" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (cached (s260-pin "cached" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (core-busy (s260-pin "core_busy" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (sampler-busy (s260-pin "sample_busy" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (done (s260-pin "done" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (winner (s260-pin "winner" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (pending (s260-pin "pending_seed" (mv-nth 1 (s03-configured-source-edge prior pins common))))))
           :in-theory (union-theories '(s03-configured-source-edge s03-parser-inputs-defined-at-clock-p
                                        binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
